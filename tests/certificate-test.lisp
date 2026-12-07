(in-package #:sat-protocol/tests)

;;; 0.5 certificates (src/certificate.lisp): the encodings the checker trusts,
;;; checked exhaustively on small scopes; the certificate front ends; the
;;; checkers on damaged certificates; a backend without the :PROOF feature.
;;; The conformance tests (minimize-, lex-, strategy-, core- and
;;; final-conflict-test) check certificates on every logging backend.

;;; ------------------------------------------- encodings, small scope
;;; For every encoding, every operand list in scope and every bound K from -1
;;; to (total weight + 1): the models of CNF-ADD-PB-AT-MOST over N fresh
;;; variables, projected on them, are exactly the assignments whose weight is
;;; at most K. So no model is lost and none is added.

(defun scope-keys (n predicate)
  "Bit strings (variable 1 first) of the assignments of 1..N satisfying
PREDICATE (a function of a vector v -> boolean, index 0 unused), sorted."
  (sort (loop for bits from 0 below (ash 1 n)
              for values = (let ((v (make-array (1+ n) :initial-element nil)))
                             (loop for i from 1 to n do (setf (aref v i) (logbitp (1- i) bits)))
                             v)
              when (funcall predicate values)
                collect (format nil "~{~:[0~;1~]~}"
                                (loop for i from 1 to n collect (aref values i))))
        #'string<))

(defun scope-weight (terms values)
  (loop for (w . l) in terms
        when (if (plusp l) (aref values l) (not (aref values (- l)))) sum w))

(defun scope-agrees-p (n terms k encoding)
  (let ((cnf (make-cnf)))
    (loop for i from 1 to n do (cnf-ensure-variable cnf i))
    (cnf-add-pb-at-most cnf terms k :encoding encoding)
    (equal (scope-keys n (lambda (v) (<= (scope-weight terms v) k)))
           (int-keys cnf n))))

(defun all-vectors (n choices)
  "Every list of length N over CHOICES."
  (if (zerop n)
      (list '())
      (loop for rest in (all-vectors (1- n) choices)
            nconc (mapcar (lambda (c) (cons c rest)) choices))))

(defun scope-run (label cases)
  "CASES: a list of (n terms). Every encoding and bound; one assertion per
encoding, listing the failures."
  (dolist (encoding '(:pairwise :sequential :totalizer :bdd :auto))
    (let ((failures '()) (count 0))
      (loop for (n terms) in cases
            for total = (reduce #'+ terms :key #'car)
            do (loop for k from -1 to (1+ total)
                     do (incf count)
                        (unless (scope-agrees-p n terms k encoding)
                          (push (list terms k) failures))))
      (ok (null failures)
          (format nil "~A, ~(~A~): ~D constraints~@[, failing ~S~]"
                  label encoding count (and failures (subseq failures 0 (min 5 (length failures)))))))))

(deftest encodings-small-scope-cardinality
  ;; Unit weights over 0..6 distinct variables.
  (scope-run "at most k of n"
             (loop for n from 0 to 6
                   collect (list n (loop for v from 1 to n collect (cons 1 v))))))

(deftest encodings-small-scope-operands
  ;; Three unit operands over two variables: every choice of polarity,
  ;; repetition and complement.
  (scope-run "repeated and complementary operands"
             (mapcar (lambda (lits) (list 2 (mapcar (lambda (l) (cons 1 l)) lits)))
                     (all-vectors 3 '(1 -1 2 -2)))))

(deftest encodings-small-scope-weights
  ;; Every weight vector over {0, 1, 2, 3} for 1..3 variables, over {1, 2, 3}
  ;; for 4, with mixed polarities.
  (scope-run "weighted"
             (append
              (loop for n from 1 to 3
                    nconc (mapcar (lambda (ws)
                                    (list n (loop for w in ws for v from 1
                                                  collect (cons w (if (evenp v) (- v) v)))))
                                  (all-vectors n '(0 1 2 3))))
              (mapcar (lambda (ws)
                        (list 4 (loop for w in ws for v from 1 collect (cons w (if (= v 3) -3 v)))))
                      (all-vectors 4 '(1 2 3))))))

(deftest encodings-small-scope-wrappers
  ;; CNF-ADD-AT-LEAST-K and CNF-ADD-EXACTLY-ONE (the complemented and the
  ;; two-part encodings) on 1..5 variables, every bound.
  (dolist (encoding '(:pairwise :sequential :totalizer :bdd :auto))
    (let ((failures '()))
      (loop for n from 1 to 5
            for lits = (loop for v from 1 to n collect (if (= v 2) -2 v))
            for count-true = (lambda (values)
                               (count-if (lambda (l) (if (plusp l) (aref values l) (not (aref values (- l)))))
                                         lits))
            do (loop for k from -1 to (1+ n)
                     do (let ((cnf (make-cnf)))
                          (loop for i from 1 to n do (cnf-ensure-variable cnf i))
                          (cnf-add-at-least-k cnf lits k :encoding encoding)
                          (unless (equal (scope-keys n (lambda (v) (>= (funcall count-true v) k)))
                                         (int-keys cnf n))
                            (push (list :at-least n k) failures))))
               (let ((cnf (make-cnf)))
                 (loop for i from 1 to n do (cnf-ensure-variable cnf i))
                 (cnf-add-exactly-one cnf lits :encoding encoding)
                 (unless (equal (scope-keys n (lambda (v) (= 1 (funcall count-true v))))
                                (int-keys cnf n))
                   (push (list :exactly-one n) failures))))
      (ok (null failures) (format nil "~(~A~): at least k, exactly one~@[, failing ~S~]"
                                  encoding failures)))))

;;; ------------------------------------------------------ front ends

(defun logging-reference ()
  (make-instance 'reference-backend :propagate t :proof t))

(deftest certificate-optimum-front-end
  (multiple-value-bind (model cost optimal-p certificate)
      (minimize (f '(:and (:or "a" "b") (:or "b" "c")))
                (list (cons 2 "a") (cons 3 "b") (cons 2 "c"))
                :certificate t :backend (logging-reference))
    (ok (and model (eql 3 cost) optimal-p))
    (ok (typep certificate 'optimum-certificate))
    (ok (equal '(3) (certificate-costs certificate)) "one level")
    (ok (eq :unsat (proof-record-status (first (certificate-proofs certificate)))))
    (ok (eq t (sat-protocol/conformance:check-optimum-certificate certificate))))
  (testing "lex: one proof per level of positive cost"
    (multiple-value-bind (model cost optimal-p certificate)
        (minimize (f '(:or "a" "b")) (list :lex (list (cons 1 "a")) (list (cons 1 "b")))
                  :certificate t :backend (logging-reference) :strategy :core-guided)
      (declare (ignore model))
      (ok (and (equal '(0 1) cost) optimal-p))
      (ok (null (first (certificate-proofs certificate))) "cost 0: no proof")
      (ok (second (certificate-proofs certificate)))
      (ok (eq t (sat-protocol/conformance:check-optimum-certificate certificate)))))
  (testing "unsatisfiable: exactly two values"
    (ok (equal '(nil nil)
               (multiple-value-list (minimize (f '(:and "a" (:not "a"))) (list (cons 1 "a"))
                                              :certificate t :backend (logging-reference))))))
  (testing "not proven optimal: no certificate"
    (multiple-value-bind (model cost optimal-p certificate)
        (minimize (f '(:or "a" "b")) (list (cons 1 "a") (cons 1 "b"))
                  :hint '("a" "b") :budget 0 :certificate t :backend (logging-reference))
      (declare (ignore model))
      (ok (and cost (not optimal-p) (null certificate))))))

(deftest certificate-core-front-end
  (multiple-value-bind (core unsat certificate)
      (unsat-core (sat-true)
                  :named (list (cons "root" (f "app")) (cons "other" (f "c"))
                               (cons "dep" (f '(:implies "app" "lib"))) (cons "pin" (f '(:not "lib"))))
                  :certificate t :backend (logging-reference))
    (ok (and unsat (equal '("root" "dep" "pin") core)))
    (ok (typep certificate 'core-certificate))
    (ok (= 4 (length (certificate-inputs certificate))) "every selector is an input")
    (ok (= 3 (length (certificate-core certificate))))
    (ok (eq t (sat-protocol/conformance:check-core-certificate certificate))))
  (ok (equal '(nil nil)
             (multiple-value-list (unsat-core (f '(:or "a" "b")) :assumptions '("a" "b")
                                                                 :certificate t
                                                                 :backend (logging-reference))))
      "satisfiable: exactly two values"))

(deftest certificate-own-collector
  ;; The certificate searches stay out of the call's :PROOF sink.
  (let ((c (make-proof-collector)) (d (make-proof-collector)))
    (minimize (f '(:or "a" "b")) (list (cons 1 "a") (cons 1 "b")) :backend (logging-reference)
                                                                   :proof c)
    (minimize (f '(:or "a" "b")) (list (cons 1 "a") (cons 1 "b")) :backend (logging-reference)
                                                                   :proof d :certificate t)
    (ok (= (length (proof-records c)) (length (proof-records d))))))

(deftest certificate-unsupported
  (let ((plain (make-instance 'reference-backend :propagate t)))
    (ok (signals (minimize (f "a") (list (cons 1 "a")) :backend plain :certificate t)
                 'sat-proof-unsupported))
    (ok (signals (unsat-core (f "a") :assumptions (list (sat-not (sat-var "a")))
                                     :backend plain :certificate t)
                 'sat-proof-unsupported))
    (ok (equal (list (list (cons "a" t) (cons "b" t)) 4 t)
               (handler-bind ((sat-proof-unsupported #'continue))
                 (multiple-value-list
                  (minimize (f '(:and "a" "b")) (list (cons 1 "a") (cons 3 "b"))
                            :backend plain :certificate t))))
        "CONTINUE: the usual three values")
    (ok (null (handler-bind ((sat-proof-unsupported #'continue))
                (certify-optimum plain (clauses->cnf '((1)) 1) '((1 . 1)) '(1))))
        "CONTINUE: no certificate")))

;;; ------------------------------------------------ damaged certificates

(defun damaged (certificate &rest slots)
  "A copy of CERTIFICATE with SLOTS (initarg value ...) replaced."
  (etypecase certificate
    (optimum-certificate
     (apply #'make-instance 'optimum-certificate
            (append slots
                    (list :cnf (certificate-cnf certificate)
                          :assumptions (certificate-assumptions certificate)
                          :objective (certificate-objective certificate)
                          :literals (certificate-literals certificate)
                          :costs (certificate-costs certificate)
                          :encoding (certificate-encoding certificate)
                          :proofs (certificate-proofs certificate)))))
    (core-certificate
     (apply #'make-instance 'core-certificate
            (append slots
                    (list :cnf (certificate-cnf certificate)
                          :inputs (certificate-inputs certificate)
                          :core (certificate-core certificate)
                          :proof (certificate-proof certificate)))))))

(deftest certificate-checker-refuses-damage
  (let* ((cnf (clauses->cnf '((1 2) (2 3)) 3))
         (objective '((2 . 1) (3 . 2) (2 . 3)))
         (good (certify-optimum (logging-reference) cnf objective '(-1 2 -3))))
    (flet ((reason (c) (nth-value 1 (sat-protocol/conformance:check-optimum-certificate c))))
      (ok (eq t (sat-protocol/conformance:check-optimum-certificate good)))
      (ok (null (certify-optimum (logging-reference) cnf objective '(1 -2 3)))
          "cost 4 is not optimal: no certificate")
      (ok (eq :cost (reason (damaged good :costs '(2)))) "a cost below the model's")
      (ok (eq :model (reason (damaged good :literals '(-1 -2 -3)))) "not a model")
      (ok (eq :unassigned (reason (damaged good :literals '(2 -3)))) "an objective variable left out")
      (ok (eq :missing-proof (reason (damaged good :proofs '(nil)))))
      (ok (eq :proof (reason (damaged good :objective '((2 . 1) (3 . 2) (0 . 3)))))
          "an objective with a cheaper model: no proof refutes its bound")))
  (let ((good (certify-core (logging-reference) (clauses->cnf '((-1 2) (-2 3)) 4) '(4 1 -3) '(1 -3))))
    (flet ((reason (c &rest keys)
             (nth-value 1 (apply #'sat-protocol/conformance:check-core-certificate c keys))))
      (ok (eq t (sat-protocol/conformance:check-core-certificate good)))
      (ok (eq :not-an-input (reason good :inputs '(4 1))) "a member that is not an input")
      (ok (eq :proof (reason (damaged good :core '(1)))) "a core too small")
      (ok (null (certify-core (logging-reference) (clauses->cnf '((-1 2) (-2 3)) 4) '(4 1 -3) '(4 1)))
          "a satisfiable core: no certificate"))))

;;; ------------------------------------------------- limits (sat-protocol#16)
;;; :BUDGET / :TIMEOUT bound the certificate searches too.

(defclass slow-certificate-backend (reference-backend) ()
  (:documentation "A logging reference backend whose searches under a proof
collector (the certificate searches) spend 100 decisions first when given a
:BUDGET."))

(defmethod backend-solve :around ((backend slow-certificate-backend) cnf &key budget &allow-other-keys)
  (when (and budget (typep *proof-sink* 'proof-collector))
    (let ((b budget))
      (dotimes (i 100) (setf b (signal-budget-exceeded b)))))
  (call-next-method))

(deftest certificate-limits
  (let ((cnf (clauses->cnf '((1 2) (2 3)) 3))
        (objective '((2 . 1) (3 . 2) (2 . 3))))
    (testing "certify-optimum out of decisions: (values NIL :BUDGET)"
      (ok (equal '(nil :budget)
                 (multiple-value-list
                  (certify-optimum (logging-reference) (clauses->cnf (pigeonhole 4 3) 12)
                                   '((1 . 1)) '(1) :budget 3)))))
    (testing "certify-optimum out of time: (values NIL :TIMEOUT)"
      (ok (equal '(nil :timeout)
                 (multiple-value-list
                  (certify-optimum (logging-reference) (clauses->cnf (pigeonhole 4 3) 12)
                                   '((1 . 1)) '(1) :timeout 0)))))
    (testing "within the limits: the same certificate"
      (let ((c (certify-optimum (logging-reference) cnf objective '(-1 2 -3) :budget 1000 :timeout 60)))
        (ok (typep c 'optimum-certificate))
        (ok (eq t (sat-protocol/conformance:check-optimum-certificate c))))))
  (testing "MINIMIZE :BUDGET: the certificate searches run out, the optimum still comes back"
    (multiple-value-bind (model cost optimal-p certificate)
        (minimize (f '(:and (:or "a" "b") (:or "b" "c")))
                  (list (cons 2 "a") (cons 3 "b") (cons 2 "c"))
                  :certificate t :budget 50
                  :backend (make-instance 'slow-certificate-backend :propagate t :proof t))
      (ok (and model (eql 3 cost) optimal-p))
      (ok (null certificate) "no certificate"))
    (multiple-value-bind (model cost optimal-p certificate)
        (minimize (f '(:and (:or "a" "b") (:or "b" "c")))
                  (list (cons 2 "a") (cons 3 "b") (cons 2 "c"))
                  :certificate t :budget 500
                  :backend (make-instance 'slow-certificate-backend :propagate t :proof t))
      (ok (and model (eql 3 cost) optimal-p))
      (ok (typep certificate 'optimum-certificate) "enough budget: a certificate"))))
