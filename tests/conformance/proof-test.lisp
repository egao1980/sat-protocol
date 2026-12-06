(in-package #:sat-protocol/conformance)

;;; 0.4 proofs on *SAT-BACKEND* (proof.lisp's rules). Every answer the suite
;;; gets with a proof sink is checked: a SAT record's literals satisfy the CNF
;;; the backend saw, an UNSAT record's DRAT lines refute it (CHECK-UNSAT-PROOF,
;;; proof-check.lisp). A backend without the :PROOF feature skips every check.
;;; Each check is a DEFINE-PROOF-CHECK, so sat-protocol/tests also runs them on
;;; a stateful session backend, and on a backend without the feature.

(defvar *proof-checks* '()
  "Names of the proof checks, in definition order.")

(defun logging-backend-p (&optional (backend *sat-backend*))
  "True when BACKEND advertises the :PROOF feature."
  (and backend (member :proof (backend-features backend)) t))

(defun %run-proof-check (name)
  "Run the check NAME on *SAT-BACKEND*: :PASSED, or :SKIPPED (no :PROOF feature)."
  (if (logging-backend-p)
      (progn (funcall name) :passed)
      (progn (skip (format nil "~(~A~): the backend has no :PROOF feature" name))
             :skipped)))

(defmacro define-proof-check (name &body body)
  "Define the check function NAME and a DEFTEST running it (skipped without
the :PROOF feature)."
  `(progn
     (defun ,name () ,@body)
     (unless (member ',name *proof-checks*)
       (setf *proof-checks* (append *proof-checks* (list ',name))))
     (deftest ,name (%run-proof-check ',name))))

(defun run-proof-checks (backend)
  "Run every proof check with *SAT-BACKEND* bound to BACKEND, each in a TESTING
context (call inside a DEFTEST). Returns the list of :PASSED / :SKIPPED."
  (let ((*sat-backend* backend))
    (loop for check in *proof-checks*
          collect (let (result)
                    (testing (string-downcase (symbol-name check))
                      (setf result (%run-proof-check check)))
                    result))))

;;; --------------------------------------------------------------- helpers

(defun records-check-p (collector label)
  "Check every record of COLLECTOR. Returns (values sat-count unsat-count)."
  (let ((sat 0) (unsat 0))
    (dolist (r (proof-records collector))
      (multiple-value-bind (ok line reason) (check-proof-record r)
        (ok ok (format nil "~A: ~(~A~) record checks~@[ (line ~D~@[, ~(~A~)~])~]"
                       label (proof-record-status r) line reason))
        (case (proof-record-status r)
          (:sat (incf sat))
          (:unsat (incf unsat)))))
    (values sat unsat)))

(defun fixture-cnf (name)
  (read-dimacs (fixture-path name)))

(defun last-record (collector)
  (car (last (proof-records collector))))

(defun %php-proof ()
  "PHP(4,3) as clauses, and the backend's proof of it (one UNSAT record)."
  (multiple-value-bind (clauses n) (pigeonhole 4 3)
    (let ((c (make-proof-collector)))
      (ok (null (nth-value 1 (solve (clauses->cnf clauses n) :proof c))) "PHP(4,3) is UNSAT")
      (values clauses n (last-record c)))))

;;; ---------------------------------------------------------------- checks

(define-proof-check proof-unsat-fixtures
  (dolist (name '("tiny-unsat.cnf" "php-4-3.cnf" "rand3-20-91-unsat.cnf"))
    (let ((c (make-proof-collector)))
      (ok (equal '(nil nil) (multiple-value-list (solve (fixture-cnf name) :proof c)))
          (format nil "~A: UNSAT" name))
      (ok (proof-records c) (format nil "~A: a record per search" name))
      (let ((r (last-record c)))
        (ok (eq :unsat (proof-record-status r)) (format nil "~A: the last search is UNSAT" name))
        (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)))
            (format nil "~A: the proof checks" name)))
      (records-check-p c name))))

(define-proof-check proof-sat-models
  (dolist (name '("tiny-sat.cnf" "rand3-20-91-sat.cnf" "satlib-style.cnf"))
    (let ((c (make-proof-collector)))
      (ok (nth-value 1 (solve (fixture-cnf name) :proof c)) (format nil "~A: SAT" name))
      (let ((r (last-record c)))
        (ok (eq :sat (proof-record-status r)))
        (ok (eq t (check-model (proof-record-cnf r) (proof-record-literals r)))
            (format nil "~A: the model satisfies the CNF the backend saw" name)))))
  ;; The record holds the CNF after TO-CNF and the cardinality encodings.
  (let* ((formula (sat-and (sat-at-most-k (mapcar #'sat-var '(a b c d)) 2 :encoding :totalizer)
                           (sat-or (sat-var 'a) (sat-var 'b))))
         (c (make-proof-collector)))
    (ok (nth-value 1 (solve formula :proof c)))
    (let ((r (last-record c)) (expected (to-cnf formula)))
      (ok (= (cnf-clause-count expected) (cnf-clause-count (proof-record-cnf r)))
          "the encoded clauses")
      (ok (= (cnf-variable-count expected) (cnf-variable-count (proof-record-cnf r)))
          "the encoding's auxiliaries")
      (ok (eq t (check-model (proof-record-cnf r) (proof-record-literals r)))))))

(define-proof-check proof-random-3sat
  (let ((rng (make-rng 1101)) (sat 0) (unsat 0))
    (dotimes (i 40)
      (let* ((clauses (random-3sat rng 12 52))
             (assumptions (and (oddp i)
                               (loop repeat 3 collect (let ((v (1+ (rng-int rng 12))))
                                                        (if (zerop (rng-int rng 2)) v (- v))))))
             (c (make-proof-collector)))
        (solve (clauses->cnf clauses 12) :assumptions (mapcar #'lit-formula assumptions) :proof c)
        (multiple-value-bind (s u) (records-check-p c (format nil "instance ~D" i))
          (incf sat s)
          (incf unsat u))))
    (ok (and (plusp sat) (plusp unsat)) (format nil "both outcomes: ~D SAT, ~D UNSAT" sat unsat))))

(define-proof-check proof-assumptions
  ;; (x1 -> x2), (x2 -> x3) under x1, -x3: the conclusion is a clause over the
  ;; negated assumptions.
  (let ((cnf (clauses->cnf '((-1 2) (-2 3) (4 5)) 5))
        (c (make-proof-collector)))
    (ok (null (nth-value 1 (solve cnf :assumptions (list (lit-formula 1) (lit-formula -3))
                                      :proof c))))
    (let ((r (last-record c)))
      (ok (equal '(1 -3) (proof-record-assumptions r)) "the integer assumptions of the search")
      (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)
                                   :assumptions '(1 -3))))
      (ok (null (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)))
          "without the assumptions the CNF is SAT: no proof can check"))))

(define-proof-check proof-unsat-core
  (let ((rng (make-rng 1201)) (unsat 0))
    (dotimes (i 20)
      (let* ((clauses (random-3sat rng 6 10))
             (lits (remove-duplicates
                    (loop repeat 6 collect (let ((v (1+ (rng-int rng 6))))
                                             (if (zerop (rng-int rng 2)) v (- v))))))
             (c (make-proof-collector)))
        (unsat-core (clauses->cnf clauses 6) :assumptions (mapcar #'lit-formula lits) :proof c)
        (incf unsat (nth-value 1 (records-check-p c (format nil "core ~D" i))))
        (let ((c2 (make-proof-collector)))
          (unsat-core (clauses->cnf clauses 6) :assumptions (mapcar #'lit-formula lits)
                                               :minimal nil :proof c2)
          (records-check-p c2 (format nil "final conflict ~D" i)))))
    (ok (plusp unsat) "some searches are UNSAT")))

(define-proof-check proof-minimize
  (let ((rng (make-rng 1301)) (unsat 0))
    (dolist (strategy *strategies*)
      (dotimes (i 4)
        (let* ((clauses (random-3sat rng 8 20))
               (objective (loop for v from 1 to 8 collect (cons (1+ (rng-int rng 3)) (lit-formula v))))
               (c (make-proof-collector)))
          (minimize (clauses->cnf clauses 8) objective :strategy strategy :proof c)
          (incf unsat (nth-value 1 (records-check-p c (format nil "~(~A~) ~D" strategy i)))))))
    ;; The 0.1 path (plain arguments).
    (let ((c (make-proof-collector)))
      (minimize (clauses->cnf '((1 2) (2 3) (3 4)) 4)
                (loop for v from 1 to 4 collect (cons 1 (lit-formula v)))
                :proof c)
      (incf unsat (nth-value 1 (records-check-p c "0.1 descent"))))
    (ok (plusp unsat) "the optimum's last step is an UNSAT search with a proof")))

(define-proof-check proof-session
  (let ((c (make-proof-collector)))
    (with-sat-session (s :proof c)
      (session-add-variables s 6)
      (session-add-clauses s '((1 2) (-1 3) (-3 4) (-2 5)))
      (ok (nth-value 1 (session-solve s)))
      (ok (null (nth-value 1 (session-solve s :assumptions '(1 -4)))))
      (session-add-clauses s '((-5 6) (-6 -4)))
      (ok (null (nth-value 1 (session-solve s :assumptions '(-1 4)))))
      (ok (nth-value 1 (session-solve s :assumptions '(4))))
      (ok (eql 1 (nth-value 1 (session-minimize s '((1 . 1) (1 . 2))))))
      (session-add-clauses s '((-1) (-2)))
      (ok (null (nth-value 1 (session-solve s)))))
    (multiple-value-bind (sat unsat) (records-check-p c "session")
      (ok (>= sat 3) "a record per SAT search")
      (ok (>= unsat 3) "a record per UNSAT search"))
    (let ((r (last-record c)))
      (ok (and (eq :unsat (proof-record-status r))
               (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r))))
          "the final UNSAT call refutes every clause given so far"))))

(define-proof-check proof-stream
  ;; A stream sink writes the same lines as DRAT text.
  (let ((c (make-proof-collector))
        (text (with-output-to-string (out)
                (solve (fixture-cnf "php-4-3.cnf") :proof out))))
    (solve (fixture-cnf "php-4-3.cnf") :proof c)
    (ok (search "c status unsat" text) "the search's status")
    (ok (equal (proof-record-lines (last-record c)) (read-drat text))
        "READ-DRAT gives back the collector's lines")
    (ok (eq t (check-unsat-proof (fixture-cnf "php-4-3.cnf") text)) "the text checks")))

(define-proof-check proof-damaged
  (multiple-value-bind (clauses n r) (%php-proof)
    (let ((cnf (clauses->cnf clauses n))
          (lines (proof-record-lines r)))
      (ok (eq t (check-unsat-proof cnf lines)) "the proof checks")
      (ok (equal (list nil (1+ 0) :no-conflict) (multiple-value-list (check-unsat-proof cnf '())))
          "no lines: PHP(4,3) is not refuted by unit propagation")
      (ok (equal '(nil 1 :not-implied)
                 (multiple-value-list (check-unsat-proof cnf (cons '(:add) lines))))
          "the empty clause first: refused at line 1")
      (ok (eq :malformed (nth-value 2 (check-unsat-proof cnf (cons '(:add 1 0) lines))))
          "a 0 literal")
      ;; Each pigeon's at-least-one clause dropped: PHP(3,3) is satisfiable, so
      ;; no proof of it can check.
      (dotimes (pigeon 4)
        (let ((weakened (clauses->cnf (remove (nth pigeon clauses) clauses :test #'equal) n)))
          (ok (null (check-unsat-proof weakened lines))
              (format nil "pigeon ~D's clause removed: refused" (1+ pigeon))))))))
