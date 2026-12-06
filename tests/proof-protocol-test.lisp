(in-package #:sat-protocol/tests)

;;; 0.4 proofs: the sink protocol, the DRAT reader and writer, the front ends'
;;; :PROOF argument, the conformance checker on hand-written proofs (good and
;;; damaged), the conformance proof checks on a stateful session backend and on
;;; a backend without the feature, and an optional drat-trim cross-check.

;;; ------------------------------------------------------------- the checker

(defparameter *xor-unsat* '((1 2) (1 -2) (-1 2) (-1 -2))
  "Every assignment of x1, x2 falsifies a clause; no unit clause.")

(deftest checker-accepts-rup-proofs
  (ok (eq t (check-unsat-proof (clauses->cnf *xor-unsat* 2) '((:add 1) (:add)))))
  (ok (eq t (check-unsat-proof *xor-unsat* '((:add 1) (:add)))) "a clause list is a CNF")
  (ok (eq t (check-unsat-proof (clauses->cnf *xor-unsat* 2) '((:add 1) (:delete 1 2) (:add))))
      "a deletion that leaves enough")
  (ok (eq t (check-unsat-proof (clauses->cnf *xor-unsat* 2) '((:add 1 -1) (:add 1) (:add))))
      "a tautology is implied")
  (ok (eq t (check-unsat-proof (clauses->cnf '((1) (-1)) 1) '()))
      "unit propagation refutes the CNF: nothing to add")
  (ok (eq t (check-unsat-proof (clauses->cnf '(()) 1) '())) "the empty clause in the input"))

(deftest checker-refuses-damaged-proofs
  (let ((cnf (clauses->cnf *xor-unsat* 2)))
    (ok (equal '(nil 1 :not-implied) (multiple-value-list (check-unsat-proof cnf '((:add)))))
        "the empty clause is not implied by unit propagation alone")
    (ok (equal '(nil 2 :no-conflict)
               (multiple-value-list (check-unsat-proof '((1 2) (-1 2)) '((:add 2)))))
        "an implied lemma, no conclusion")
    (ok (equal '(nil 3 :not-implied)
               (multiple-value-list (check-unsat-proof cnf '((:add 1) (:delete 1) (:add)))))
        "deleting the lemma it needs")
    (ok (equal '(nil 1 :malformed) (multiple-value-list (check-unsat-proof cnf '((:add 1 0))))))
    (ok (equal '(nil 1 :malformed) (multiple-value-list (check-unsat-proof cnf '((:frob 1))))))
    (ok (equal '(nil 1 :malformed) (multiple-value-list (check-unsat-proof cnf '((:add 1.5)))))))
  ;; Neither RUP nor RAT: F = (-1 2), lemma (1).
  (ok (equal '(nil 1 :not-implied)
             (multiple-value-list (check-unsat-proof '((-1 2)) '((:add 1) (:add))))))
  ;; A satisfiable CNF: no proof checks.
  (ok (null (check-unsat-proof '((1 2) (-1 2)) '((:add 2) (:add -2) (:add))))))

(deftest checker-rat
  ;; (3 1) is RAT on 3 (no clause holds -3), not RUP.
  (ok (equal '(nil 2 :no-conflict)
             (multiple-value-list (check-unsat-proof '((1 2) (-1 2)) '((:add 3 1))))))
  ;; Blocked-clause style: x3 <-> (x1 and x2) defined by RAT steps, then used.
  (ok (eq t (check-unsat-proof *xor-unsat*
                               '((:add -3 1) (:add -3 2) (:add 3 -1 -2) (:add 1) (:add)))))
  ;; The pivot is the first literal: (1 3) on pivot 1 is not RAT here.
  (ok (equal '(nil 1 :not-implied)
             (multiple-value-list (check-unsat-proof '((-1 2) (-2)) '((:add 1 3)))))))

(deftest checker-assumptions
  (let ((cnf (clauses->cnf '((-1 2) (-2 3)) 3)))
    (ok (eq t (check-unsat-proof cnf '((:add -1 3)) :assumptions '(1 -3))))
    (ok (eq t (check-unsat-proof cnf '() :assumptions '(1 -3)))
        "unit propagation from the assumptions conflicts")
    (ok (equal '(nil 1 :no-conflict) (multiple-value-list (check-unsat-proof cnf '() :assumptions '(1))))
        "x1 alone is consistent")
    (ok (eq t (check-unsat-proof '((1 2)) '() :assumptions '(3 -3)))
        "contradictory assumptions")))

(deftest checker-models
  (ok (eq t (check-model '((1 2) (-1 3)) '(1 3))))
  (ok (eq t (check-model '((1 2) (-1 3)) '(-1 2))) "a partial assignment covering each clause")
  (ok (null (check-model '((1 2) (-1 3)) '(1 -3))))
  (ok (null (check-model '((1 2)) '(1 -1))) "a variable at most once")
  (ok (null (check-model '((1 2)) '(1) :assumptions '(-1))) "the assumptions hold")
  (ok (eq t (check-model (clauses->cnf '((1 2)) 2) '(2) :assumptions '(2)))))

;;; ------------------------------------------------------------------- DRAT

(deftest drat-read-write
  (let ((lines '((:add 1 -2) (:delete 1 -2) (:add 3) (:add))))
    (ok (equal (format nil "1 -2 0~%d 1 -2 0~%3 0~%0~%") (write-drat lines nil)))
    (ok (equal lines (read-drat (write-drat lines nil))) "round trip")
    (ok (equal lines (read-drat (format nil "c a comment~%1 -2~% 0~%d 1 -2 0 3 0~%~%0~%")))
        "comments, blank lines, a clause across lines, two on one line")
    (ok (eq lines (write-drat lines (make-broadcast-stream))) "a stream: returns PROOF"))
  (ok (signals (read-drat (format nil "1 x 0~%")) 'sat-dimacs-error))
  (ok (equal '((:add 2)) (handler-bind ((sat-dimacs-error (lambda (c) (declare (ignore c))
                                                             (invoke-restart 'skip-line))))
                           (read-drat (format nil "1 x 0~%2 0~%"))))
      "SKIP-LINE")
  (ok (equal '((:add 1 2)) (read-drat (format nil "1 2~%"))) "a last clause missing its 0"))

;;; ------------------------------------------------------- sinks, front ends

(defun logging-backend ()
  (make-instance 'reference-backend :propagate t :proof t))

(deftest proof-features
  (ok (null (backend-features (make-instance 'reference-backend))) "the default: none")
  (ok (equal '(:proof) (backend-features (logging-backend)))))

(deftest proof-unsupported
  (let ((plain (make-instance 'reference-backend :propagate t))
        (c (make-proof-collector)))
    (ok (signals (solve (f '(:and "a" (:not "a"))) :backend plain :proof c) 'sat-proof-unsupported))
    (ok (signals (minimize (f "a") '((1 . "a")) :backend plain :proof c) 'sat-proof-unsupported))
    (ok (signals (unsat-core (f "a") :assumptions '((:not "a")) :backend plain :proof c)
                 'sat-proof-unsupported))
    (ok (signals (make-sat-session :backend plain :proof c) 'sat-proof-unsupported))
    (ok (eq plain (handler-case (solve (f "a") :backend plain :proof c)
                    (sat-proof-unsupported (e) (sat-proof-unsupported-backend e))))
        "the condition names the backend")
    (ok (equal '((("a" . t)) t)
               (multiple-value-list
                (handler-bind ((sat-proof-unsupported #'continue))
                  (solve (f "a") :backend plain :proof c))))
        "CONTINUE: the answer without a proof")
    (ok (null (proof-records c)) "nothing was logged")
    (ok (signals (solve (f "a") :backend (logging-backend) :proof :yes) 'type-error))))

(deftest proof-collector-records
  (let ((c (make-proof-collector)))
    (ok (equal '(nil nil) (multiple-value-list
                           (solve (clauses->cnf *xor-unsat* 2) :backend (logging-backend) :proof c))))
    (let ((records (proof-records c)))
      (ok (= 1 (length records)) "one search, one record")
      (let ((r (first records)))
        (ok (eq :unsat (proof-record-status r)))
        (ok (equal *xor-unsat* (cnf-clauses (proof-record-cnf r))))
        (ok (null (proof-record-assumptions r)))
        (ok (equal '(:add) (car (last (proof-record-lines r)))) "ends with the empty clause")
        (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r))))
        (ok (eq t (check-proof-record r)))))
    (solve (f '(:or "a" "b")) :backend (logging-backend) :proof c)
    (let ((r (second (proof-records c))))
      (ok (eq :sat (proof-record-status r)) "records accumulate in order")
      (ok (eq t (check-model (proof-record-cnf r) (proof-record-literals r)))))))

(deftest proof-no-sink-no-record
  ;; A logging backend writes nothing when no sink is given, and an outer
  ;; collector sees nothing from a front end called without :PROOF.
  (let ((c (make-proof-collector)))
    (let ((*proof-sink* c))
      (ok (null (nth-value 1 (solve (clauses->cnf *xor-unsat* 2) :backend (logging-backend))))))
    (ok (null (proof-records c)))))

(deftest proof-record-problem-pair
  ;; The DIMACS / DRAT pair an outside checker reads: assumptions as units, the
  ;; empty clause at the end.
  (let ((c (make-proof-collector)))
    (solve (clauses->cnf '((-1 2) (-2 3)) 3) :assumptions (list (sat-var 1) (sat-not (sat-var 3)))
                                              :backend (logging-backend) :proof c)
    (let* ((r (first (proof-records c)))
           (problem (proof-record-problem r))
           (drat (write-drat r nil)))
      (ok (equal '((-1 2) (-2 3) (1) (-3)) (cnf-clauses problem)))
      (ok (equal '((-1 2) (-2 3)) (cnf-clauses (proof-record-cnf r))) "the record is unchanged")
      (ok (equal '(:add) (car (last (read-drat drat)))) "ends with the empty clause")
      (ok (eq t (check-unsat-proof problem drat))))))

(deftest proof-drat-sink
  (let ((text (with-output-to-string (out)
                (let ((sink (make-drat-sink out)))
                  (proof-begin sink (clauses->cnf *xor-unsat* 2) '(1))
                  (proof-add sink '(1))
                  (proof-delete sink #(1 2))
                  (proof-add sink '())
                  (proof-end sink :unsat)))))
    (ok (equal (format nil "c search 1~%c assumptions 1~%1 0~%d 1 2 0~%0~%c status unsat~%") text))))

(deftest proof-line-outside-a-search
  (ok (signals (proof-add (make-proof-collector) '(1)) 'sat-error)))

;;; --------------------------------------------- conformance proof checks

(deftest proof-checks-stateful-session
  ;; Every conformance proof check on a logging backend with a stateful
  ;; session: one record per session search over every clause pushed so far.
  (ok (every (lambda (r) (eq r :passed))
             (run-proof-checks (make-instance 'reference-session-backend :propagate t :proof t)))))

(deftest proof-checks-skip-without-the-feature
  (ok (every (lambda (r) (eq r :skipped))
             (run-proof-checks (make-instance 'reference-backend :propagate t)))))

;;; ----------------------------------------------- drat-trim (optional)

(defun %find-program (name)
  "NAME's path from $SAT_DRAT_TRIM or a PATH directory, or NIL."
  (let ((explicit (uiop:getenv "SAT_DRAT_TRIM")))
    (if (and explicit (plusp (length explicit)))
        (probe-file explicit)
        (loop for dir in (uiop:split-string (or (uiop:getenv "PATH") "")
                                            :separator (if (uiop:os-windows-p) ";" ":"))
              for path = (and (plusp (length dir))
                              (probe-file (merge-pathnames name (uiop:ensure-directory-pathname dir))))
              when path return path))))

(defun %drat-trim (program cnf drat)
  "Run drat-trim on CNF (a CNF) and DRAT (text): true when it says VERIFIED."
  (uiop:with-temporary-file (:pathname cnf-path :type "cnf")
    (uiop:with-temporary-file (:pathname drat-path :type "drat")
      (with-open-file (out cnf-path :direction :output :if-exists :supersede)
        (write-dimacs cnf out))
      (with-open-file (out drat-path :direction :output :if-exists :supersede)
        (write-string drat out))
      (multiple-value-bind (code output)
          (stack-process:run (list (namestring program) (namestring cnf-path) (namestring drat-path))
                             :output :string :error-output nil :timeout 60)
        (and (eql code 0) (search "s VERIFIED" output) t)))))

(deftest drat-trim-cross-check
  (let ((program (%find-program "drat-trim")))
    (if (null program)
        (skip "drat-trim not found (PATH or $SAT_DRAT_TRIM)")
        (let ((records '()))
          (dolist (name '("tiny-unsat.cnf" "php-4-3.cnf" "rand3-20-91-unsat.cnf"))
            (let ((c (make-proof-collector)))
              (solve (read-dimacs (fixture-path name)) :backend (logging-backend) :proof c)
              (push (cons name (car (last (proof-records c)))) records)))
          (let ((c (make-proof-collector)))
            (solve (clauses->cnf '((-1 2) (-2 3) (4 5)) 5)
                   :assumptions (list (sat-var 1) (sat-not (sat-var 3)))
                   :backend (logging-backend) :proof c)
            (push (cons "under assumptions" (first (proof-records c))) records))
          ;; 0.5: a certificate's proof is an ordinary record.
          (let ((certificate (nth-value 3 (minimize (f '(:and (:or "a" "b") (:or "b" "c")))
                                                    (list (cons 2 "a") (cons 3 "b") (cons 2 "c"))
                                                    :certificate t :backend (logging-backend)))))
            (push (cons "optimum certificate" (first (certificate-proofs certificate))) records))
          (loop for (name . r) in (reverse records)
                do (ok (eq :unsat (proof-record-status r)))
                   (ok (%drat-trim program (proof-record-problem r) (write-drat r nil))
                       (format nil "~A: drat-trim verifies the proof" name)))
          ;; Damaged: PHP(4,3)'s proof against PHP(3,3) (satisfiable).
          (let* ((r (cdr (assoc "php-4-3.cnf" records :test #'equal)))
                 (clauses (rest (cnf-clauses (proof-record-cnf r)))))
            (ok (not (%drat-trim program (clauses->cnf clauses 12) (write-drat r nil)))
                "drat-trim refuses the proof of a weakened CNF too"))))))
