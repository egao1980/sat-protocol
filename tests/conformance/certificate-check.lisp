;;;; 0.5 certificate checkers (sat-protocol's src/certificate.lisp), written
;;;; apart from every backend on top of CHECK-MODEL and CHECK-UNSAT-PROOF
;;;; (proof-check.lisp). The bound problems are rebuilt here with
;;;; CNF-ADD-PB-AT-MOST: the encodings are trusted (sat-protocol/tests checks
;;;; them exhaustively on small scopes).
;;;;
;;;; (check-optimum-certificate certificate)
;;;;   1. CHECK-MODEL of the literals on the CNF under the assumptions;
;;;;   2. every objective variable has a value, and the cost per level,
;;;;      recomputed here from the entries as given, is the claimed one;
;;;;   3. per level i of cost c_i > 0, the proof refutes the bound problem
;;;;      rebuilt here: a copy of the CNF, "level j <= c_j" for j < i, "level i
;;;;      <= c_i - 1", in that order, with the certificate's encoding, under
;;;;      the assumptions.
;;;;   -> T, or (values NIL REASON DETAIL): :MODEL (the clause left false),
;;;;   :UNASSIGNED (the variable), :COST (the level index), :MISSING-PROOF
;;;;   (the level index), :PROOF ((level line why) from CHECK-UNSAT-PROOF).
;;;; (check-core-certificate certificate &key inputs)
;;;;   1. every core member is one of INPUTS (default: the certificate's);
;;;;   2. the proof refutes the CNF under the core alone.
;;;;   -> T, or (values NIL :NOT-AN-INPUT member) / (values NIL :PROOF (line
;;;;   why)).
;;;; (minimize* ...) and (unsat-core* ...): MINIMIZE and UNSAT-CORE as the
;;;; tests call them; on a logging backend they also ask for the certificate
;;;; and check it (one assertion each), returning the usual values only.

(in-package #:sat-protocol/conformance)

(defun %level-list (objective)
  (if (and (consp objective) (eq (first objective) :lex))
      (rest objective)
      (list objective)))

(defun check-optimum-certificate (certificate)
  "T when CERTIFICATE (an OPTIMUM-CERTIFICATE) checks, else (values NIL reason
detail). See the header of certificate-check.lisp."
  (let ((cnf (certificate-cnf certificate))
        (assumptions (certificate-assumptions certificate))
        (literals (certificate-literals certificate))
        (levels (%level-list (certificate-objective certificate)))
        (claimed (certificate-costs certificate))
        (proofs (certificate-proofs certificate))
        (values (make-hash-table)))
    (multiple-value-bind (ok clause) (check-model cnf literals :assumptions assumptions)
      (unless ok
        (return-from check-optimum-certificate (values nil :model clause))))
    (dolist (l literals)
      (setf (gethash (abs l) values) (plusp l)))
    (let ((costs (loop for level in levels
                       collect (loop for (weight . literal) in level
                                     for v = (abs literal)
                                     do (unless (nth-value 1 (gethash v values))
                                          (return-from check-optimum-certificate
                                            (values nil :unassigned v)))
                                     when (eq (gethash v values) (plusp literal))
                                       sum weight))))
      (unless (and (= (length costs) (length claimed) (length proofs))
                   (every #'eql costs claimed))
        (return-from check-optimum-certificate
          (values nil :cost (or (mismatch costs claimed) (length costs)))))
      (loop for level in levels
            for cost in costs
            for proof in proofs
            for i from 0
            when (plusp cost)
              do (unless proof
                   (return-from check-optimum-certificate (values nil :missing-proof i)))
                 (let ((bound (copy-cnf cnf)))
                   (loop for earlier in levels
                         for c in costs
                         repeat i
                         do (cnf-add-pb-at-most bound earlier c
                                                :encoding (certificate-encoding certificate)))
                   (cnf-add-pb-at-most bound level (1- cost)
                                       :encoding (certificate-encoding certificate))
                   (multiple-value-bind (ok line why)
                       (check-unsat-proof bound proof :assumptions assumptions)
                     (unless ok
                       (return-from check-optimum-certificate
                         (values nil :proof (list i line why))))))))
    t))

(defun check-core-certificate (certificate &key (inputs (certificate-inputs certificate)))
  "T when CERTIFICATE (a CORE-CERTIFICATE) checks against INPUTS, else (values
NIL reason detail). See the header of certificate-check.lisp."
  (let ((core (certificate-core certificate)))
    (dolist (member core)
      (unless (member member inputs)
        (return-from check-core-certificate (values nil :not-an-input member))))
    (multiple-value-bind (ok line why)
        (check-unsat-proof (certificate-cnf certificate) (certificate-proof certificate)
                           :assumptions core)
      (if ok t (values nil :proof (list line why))))))

;;; ------------------------------------------------------- test wrappers

(defun %logging-call-p (keys)
  (logging-backend-p (or (getf keys :backend) *sat-backend*)))

(defun minimize* (formula objective &rest keys)
  "MINIMIZE; on a logging backend the certificate of a proven optimum is
checked too. Returns MINIMIZE's usual values."
  (if (%logging-call-p keys)
      (let ((values (multiple-value-list
                     (apply #'minimize formula objective :certificate t keys))))
        (destructuring-bind (&optional model cost optimal-p certificate) values
          (declare (ignore model))
          (cond ((null cost) (values nil nil))
                (t (when optimal-p
                     (multiple-value-bind (ok reason detail)
                         (and certificate (check-optimum-certificate certificate))
                       (ok (and ok (equal (certificate-costs certificate)
                                          (if (listp cost) cost (list cost))))
                           (format nil "the optimum ~S has a checked certificate~@[ (~S ~S)~]"
                                   cost reason detail))))
                   (values-list (subseq values 0 3))))))
      (apply #'minimize formula objective keys)))

(defun unsat-core* (formula &rest keys)
  "UNSAT-CORE; on a logging backend the core's certificate is checked too.
Returns UNSAT-CORE's usual values."
  (if (%logging-call-p keys)
      (multiple-value-bind (core unsat certificate)
          (apply #'unsat-core formula :certificate t keys)
        (cond (unsat
               (multiple-value-bind (ok reason detail)
                   (and certificate (check-core-certificate certificate))
                 (ok (and ok (= (length core) (length (certificate-core certificate))))
                     (format nil "the core has a checked certificate~@[ (~S ~S)~]" reason detail)))
               (values core t))
              (t (values nil nil))))
      (apply #'unsat-core formula keys)))
