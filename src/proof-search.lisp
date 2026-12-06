;;;; Proof records around the backend GFs (0.4.0; the rules are in proof.lisp).
;;;; :AROUND methods on SAT-BACKEND: with no sink bound they only test
;;;; *PROOF-SINK* (or, on a session, its proof slot) and call the next method.

(in-package #:sat-protocol)

(defun %end-record (sink kind done values)
  "PROOF-END on SINK for a search of KIND (:SOLVE or :FINAL) that returned
VALUES, or :UNKNOWN when it did not finish (DONE NIL)."
  (cond ((not done) (proof-end sink :unknown))
        ((eq kind :solve)
         (destructuring-bind (&optional literals sat &rest more) values
           (declare (ignore more))
           (if sat
               (proof-end sink :sat :literals literals)
               (proof-end sink :unsat))))
        (t
         (destructuring-bind (&optional core unsat literals &rest more) values
           (declare (ignore more))
           (if unsat
               (proof-end sink :unsat :core core)
               (proof-end sink :sat :literals literals))))))

(defun %bracket (sink cnf assumptions kind thunk)
  "THUNK's values; its search is one record of SINK."
  (let ((values '()) (done nil))
    (proof-begin sink cnf assumptions)
    (unwind-protect
         (progn
           (setf values (let ((*%proof-open* t)) (multiple-value-list (funcall thunk))))
           (setf done t))
      (%end-record sink kind done values))
    (values-list values)))

(defmethod backend-solve :around ((backend sat-backend) cnf &key assumptions &allow-other-keys)
  (let ((sink *proof-sink*))
    ;; The session path's proxy is no search: the real backend's session GFs are.
    (if (and sink (not *%proof-open*) (not (typep backend '%session-proxy)))
        (%bracket sink cnf assumptions :solve #'call-next-method)
        (call-next-method))))

(defmethod backend-final-conflict :around ((backend sat-backend) cnf assumptions &key &allow-other-keys)
  (let ((sink *proof-sink*))
    (if (and sink (not *%proof-open*) (not (typep backend '%session-proxy)))
        (%bracket sink cnf assumptions :final #'call-next-method)
        (call-next-method))))

;;; ------------------------------------------------- stateful sessions

(defun %stateful-log (session)
  "SESSION's %SESSION-LOG when SESSION is stateful and logs, else NIL."
  (and (session-backend-state session) (%session-proof session)))

(defun %session-snapshot (log session)
  "A CNF with SESSION's variables and every clause the backend was given."
  (let ((scnf (%session-cnf session))
        (cnf (make-cnf)))
    (loop for i from 1 to (cnf-variable-count scnf)
          do (cnf-ensure-variable cnf (cnf-variable-name scnf i)))
    (loop for clause across (%log-inputs log)
          do (cnf-add-clause cnf clause))
    cnf))

(defun %session-bracket (log session assumptions kind thunk)
  "THUNK's values; the backend logs into LOG, then the user's sink gets one
cumulative record (every input, every line so far)."
  (let ((values '()) (done nil))
    (unwind-protect
         (progn
           (setf values (let ((*proof-sink* log) (*%proof-open* t))
                          (multiple-value-list (funcall thunk))))
           (setf done t))
      (let ((sink (%log-sink log)))
        (proof-begin sink (%session-snapshot log session) assumptions)
        (loop for (op . clause) across (%log-lines log)
              do (if (eq op :add) (proof-add sink clause) (proof-delete sink clause)))
        (%end-record sink kind done values)))
    (values-list values)))

(defmethod backend-session-add-clauses :around ((backend sat-backend) session clauses)
  (let ((log (%stateful-log session)))
    (if log
        (progn
          (dolist (clause clauses)
            (vector-push-extend (copy-list clause) (%log-inputs log)))
          ;; Lines the backend logs while taking clauses (deletions) count too.
          (let ((*proof-sink* log) (*%proof-open* t))
            (call-next-method)))
        (call-next-method))))

(defmethod backend-session-solve :around ((backend sat-backend) session
                                          &key assumptions &allow-other-keys)
  (let ((log (%stateful-log session)))
    (if (and log (not *%proof-open*))
        (%session-bracket log session assumptions :solve #'call-next-method)
        (call-next-method))))

(defmethod backend-session-final-conflict :around ((backend sat-backend) session assumptions
                                                   &key &allow-other-keys)
  (let ((log (%stateful-log session)))
    (if (and log (not *%proof-open*))
        (%session-bracket log session assumptions :final #'call-next-method)
        (call-next-method))))
