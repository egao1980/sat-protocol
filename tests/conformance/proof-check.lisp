;;;; 0.4 certificate checkers, written apart from every backend: plain, slow
;;;; Lisp over clause lists (only CNF-CLAUSES and READ-DIMACS / READ-DRAT of
;;;; sat-protocol are used to read the input).
;;;;
;;;; (check-unsat-proof cnf proof &key assumptions)
;;;;   Forward DRAT check. CNF: a CNF, a list of integer clauses, or DIMACS text
;;;;   (string, stream, pathname). PROOF: a list of lines ((:add . literals) /
;;;;   (:delete . literals)), a PROOF-RECORD (its lines), or DRAT text.
;;;;   Each added clause must be RUP against the clauses active before it
;;;;   (assign its negation, unit-propagate to a fixpoint, reach a conflict),
;;;;   or else RAT on its first literal P (every active clause D holding -P
;;;;   gives a RUP clause C + D - {-P}). A deletion removes one copy of that
;;;;   clause (literal order and repeats ignored; a missing clause is ignored).
;;;;   The proof concludes when an added clause holds only negated ASSUMPTIONS
;;;;   (the empty clause without assumptions), or when the clause of every
;;;;   negated assumption is RUP after the last line.
;;;;   -> T, or (values NIL N REASON): N the 1-based line that fails, REASON
;;;;   :MALFORMED (not an :ADD / :DELETE line of non-zero integers) or
;;;;   :NOT-IMPLIED; or N = (1+ lines) and REASON :NO-CONFLICT.
;;;; (check-model cnf literals &key assumptions)
;;;;   -> T when LITERALS (integer literals, no variable twice with both signs)
;;;;   make a literal of every clause true, and every assumption is in them;
;;;;   else (values NIL CLAUSE) with the first clause left false (or the
;;;;   assumption, or the clashing literal).
;;;; (check-proof-record record)
;;;;   :SAT -> CHECK-MODEL of its literals; :UNSAT -> CHECK-UNSAT-PROOF of its
;;;;   lines; both on its CNF under its assumptions. :UNKNOWN -> (values NIL 0
;;;;   :UNKNOWN).

(in-package #:sat-protocol/conformance)

(defun %checker-clauses (cnf)
  (etypecase cnf
    (list cnf)
    ((or string stream pathname) (cnf-clauses (read-dimacs cnf)))
    (t (cnf-clauses cnf))))

(defun %checker-lines (proof)
  (etypecase proof
    (list proof)
    ((or string stream pathname) (read-drat proof))
    (proof-record (proof-record-lines proof))))

(defun %clause-key (clause)
  (sort (remove-duplicates (copy-list clause)) #'<))

(defun %rup-p (store clause)
  "True when assigning the negation of CLAUSE and propagating the clauses of
STORE (key -> count) to a fixpoint reaches a conflict."
  (let ((assignment (make-hash-table)))
    (flet ((value (l)
             (multiple-value-bind (v bound) (gethash (abs l) assignment)
               (if bound (if (plusp l) v (not v)) :free))))
      (dolist (l clause)
        (let ((v (value l)))
          (cond ((eq v :free) (setf (gethash (abs l) assignment) (minusp l)))
                ;; L is true already: CLAUSE holds L and -L.
                (v (return-from %rup-p t)))))
      (loop
        (let ((changed nil))
          (maphash (lambda (c count)
                     (declare (ignore count))
                     (let ((free nil) (nfree 0) (sat nil))
                       (dolist (l c)
                         (let ((v (value l)))
                           (cond ((eq v :free) (incf nfree) (setf free l))
                                 (v (setf sat t) (return)))))
                       (unless sat
                         (case nfree
                           (0 (return-from %rup-p t))
                           (1 (setf (gethash (abs free) assignment) (plusp free)
                                    changed t))))))
                   store)
          (unless changed (return nil)))))))

(defun %rat-p (store clause)
  "True when CLAUSE is RAT on its first literal against STORE."
  (let ((pivot (first clause)))
    (and pivot
         (block every-resolvent
           (maphash (lambda (d count)
                      (declare (ignore count))
                      (when (member (- pivot) d)
                        (unless (%rup-p store (append clause (remove (- pivot) d)))
                          (return-from every-resolvent nil))))
                    store)
           t))))

(defun %literal-list-p (x)
  (and (listp x)
       (every (lambda (l) (and (integerp l) (/= l 0))) x)))

(defun check-unsat-proof (cnf proof &key assumptions)
  "T when PROOF refutes CNF under ASSUMPTIONS; else (values NIL LINE REASON)."
  (check-type assumptions (satisfies %literal-list-p))
  (let ((store (make-hash-table :test 'equal))
        (goal (mapcar #'- assumptions))
        (concluded nil)
        (n 0))
    (dolist (c (%checker-clauses cnf))
      (incf (gethash (%clause-key c) store 0)))
    (dolist (line (%checker-lines proof))
      (incf n)
      (unless (and (consp line)
                   (member (car line) '(:add :delete))
                   (ignore-errors (%literal-list-p (cdr line))))
        (return-from check-unsat-proof (values nil n :malformed)))
      (let* ((clause (cdr line))
             (key (%clause-key clause)))
        (ecase (car line)
          (:add
           (unless (or (%rup-p store clause) (%rat-p store clause))
             (return-from check-unsat-proof (values nil n :not-implied)))
           (incf (gethash key store 0))
           (when (subsetp clause goal)
             (setf concluded t)))
          (:delete
           (let ((count (gethash key store 0)))
             (cond ((> count 1) (decf (gethash key store)))
                   ((= count 1) (remhash key store))))))))
    (if (or concluded (%rup-p store goal))
        t
        (values nil (1+ n) :no-conflict))))

(defun check-model (cnf literals &key assumptions)
  "T when LITERALS satisfy every clause of CNF and contain every assumption;
else (values NIL what-failed)."
  (let ((true (make-hash-table)))
    (dolist (l literals)
      (when (gethash (- l) true)
        (return-from check-model (values nil l)))
      (setf (gethash l true) t))
    (dolist (a assumptions)
      (unless (gethash a true)
        (return-from check-model (values nil a))))
    (dolist (c (%checker-clauses cnf) t)
      (unless (some (lambda (l) (gethash l true)) c)
        (return-from check-model (values nil c))))))

(defun check-proof-record (record)
  "Check RECORD's answer: its model (:SAT) or its proof (:UNSAT)."
  (ecase (proof-record-status record)
    (:sat (check-model (proof-record-cnf record) (proof-record-literals record)
                       :assumptions (proof-record-assumptions record)))
    (:unsat (check-unsat-proof (proof-record-cnf record) (proof-record-lines record)
                               :assumptions (proof-record-assumptions record)))
    (:unknown (values nil 0 :unknown))))
