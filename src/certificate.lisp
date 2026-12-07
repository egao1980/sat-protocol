;;;; Certificates for optima and unsat cores (0.5.0; egao1980/sat-protocol#12,
;;;; epic egao1980/cl-stack#615). Built on the proof sink (proof.lisp): a
;;;; certificate is the claim at index level plus DRAT proofs from a backend
;;;; with the :PROOF feature. sat-protocol/conformance checks them
;;;; (CHECK-OPTIMUM-CERTIFICATE, CHECK-CORE-CERTIFICATE), apart from every
;;;; backend.
;;;;
;;;; Optimum. (certify-optimum backend cnf objective literals &key assumptions
;;;; (encoding :auto) budget timeout) -> an OPTIMUM-CERTIFICATE, or NIL when a
;;;; model cheaper than LITERALS exists (the claim is false). 0.6.1: BUDGET (the
;;;; most decisions over its searches) and TIMEOUT (seconds) bound the searches,
;;;; metered as MINIMIZE does; out of them: (values NIL :BUDGET) or (values NIL
;;;; :TIMEOUT). OBJECTIVE: plain or (:lex O1
;;;; ... On) over integer literals of CNF, as BACKEND-MINIMIZE takes it.
;;;; LITERALS: the model (integer literals), with a value for every objective
;;;; variable. COSTS: LITERALS' cost per level, from the entries as given.
;;;; Per level i with cost c_i > 0 one UNSAT search, proof logged, on the
;;;; bound problem: a copy of CNF, plus "level j <= c_j" for every j < i, plus
;;;; "level i <= c_i - 1", each added by CNF-ADD-PB-AT-MOST with ENCODING in
;;;; that order, under ASSUMPTIONS. A level of cost 0 needs no proof (NIL).
;;;; The search is the same whatever strategy found the optimum (one extra
;;;; search per level; with :CORE-GUIDED on hard instances it can cost more
;;;; than the minimisation did).
;;;;   Readers: CERTIFICATE-CNF (a private copy of CNF), -ASSUMPTIONS,
;;;;   -OBJECTIVE (as given, copied), -LITERALS, -COSTS (a list, one per level;
;;;;   one element for a plain objective), -ENCODING, -PROOFS (per level a
;;;;   PROOF-RECORD of the bound problem, or NIL).
;;;;
;;;; Core. (certify-core backend cnf inputs core) -> a CORE-CERTIFICATE, or
;;;; NIL when CNF under CORE is satisfiable. INPUTS: the integer assumptions
;;;; the core was drawn from; CORE: a list of them. One UNSAT search, proof
;;;; logged, on CNF under CORE alone.
;;;;   Readers: CERTIFICATE-CNF, CERTIFICATE-INPUTS, CERTIFICATE-CORE,
;;;;   CERTIFICATE-PROOF (a PROOF-RECORD).
;;;;
;;;; Front ends. MINIMIZE :CERTIFICATE T returns a fourth value: the
;;;; OPTIMUM-CERTIFICATE of a proven optimum (NIL when OPTIMAL-P is NIL); an
;;;; unsatisfiable problem still returns exactly (values NIL NIL). UNSAT-CORE
;;;; :CERTIFICATE T returns a third value on UNSAT: the CORE-CERTIFICATE, its
;;;; CNF holding UNSAT-CORE's selector clauses (named formula N becomes S -> N
;;;; for a fresh S) and its INPUTS the assumptions then the selectors; a
;;;; satisfiable problem still returns (values NIL NIL). Both need a backend
;;;; with :PROOF: else SAT-PROOF-UNSUPPORTED before any search (CONTINUE: no
;;;; certificate). The certificate searches log to their own collector, never
;;;; to the :PROOF sink of the call. 0.6.1: MINIMIZE :BUDGET gives them a budget
;;;; of their own (the same size), :TIMEOUT the seconds left of the call; out of
;;;; them, the fourth value is NIL.
;;;;
;;;; Trusted: the checker builds the bound problem with CNF-ADD-PB-AT-MOST,
;;;; so the encodings of cardinality.lisp are part of the trusted base
;;;; (sat-protocol/tests checks them exhaustively on small scopes), and the
;;;; front ends' mapping from formulas to CNF (TO-CNF, CNF-LITERAL).

(in-package #:sat-protocol)

(defclass optimum-certificate ()
  ((cnf :initarg :cnf :reader certificate-cnf)
   (assumptions :initarg :assumptions :reader certificate-assumptions)
   (objective :initarg :objective :reader certificate-objective)
   (literals :initarg :literals :reader certificate-literals)
   (costs :initarg :costs :reader certificate-costs)
   (encoding :initarg :encoding :reader certificate-encoding)
   (proofs :initarg :proofs :reader certificate-proofs))
  (:documentation "A model, its cost per level and, per level of positive cost,
a DRAT proof that no model is cheaper at that level (certificate.lisp)."))

(defclass core-certificate ()
  ((cnf :initarg :cnf :reader certificate-cnf)
   (inputs :initarg :inputs :reader certificate-inputs)
   (core :initarg :core :reader certificate-core)
   (proof :initarg :proof :reader certificate-proof))
  (:documentation "An unsat core drawn from INPUTS and a DRAT proof that CNF
under the core alone is UNSAT (certificate.lisp)."))

(defmethod print-object ((c optimum-certificate) stream)
  (print-unreadable-object (c stream :type t :identity t)
    (format stream "costs ~S" (certificate-costs c))))

(defmethod print-object ((c core-certificate) stream)
  (print-unreadable-object (c stream :type t :identity t)
    (format stream "core ~S" (certificate-core c))))

(defun %objective-levels (objective)
  "OBJECTIVE's levels: (O1 ... On) for (:lex O1 ... On), else (OBJECTIVE)."
  (if (and (consp objective) (eq (first objective) :lex))
      (rest objective)
      (list objective)))

(defun %literal-cost (level table)
  "The cost of LEVEL ((w . integer-literal) ...) under TABLE (v -> value)."
  (loop for (weight . literal) in level
        when (eq (gethash (abs literal) table) (plusp literal)) sum weight))

(defstruct (%cert-meter (:constructor %make-cert-meter (budget timeout)) (:conc-name %cm-)
                        (:copier nil) (:predicate nil))
  "0.6.1: the limits of one certificate's searches (sat-protocol#16)."
  budget timeout
  (start (get-internal-real-time))
  (used 0)                              ; decisions so far
  (searches 0)
  (tag (list '%cert-stop)))             ; thrown to with :BUDGET or :TIMEOUT

(defun %cert-exhausted (meter)
  "NIL while both limits allow one more decision or search; else :BUDGET or
:TIMEOUT."
  (let ((budget (%cm-budget meter)) (timeout (%cm-timeout meter)))
    (cond ((and budget (>= (%cm-used meter) budget)) :budget)
          ((and timeout (>= (- (get-internal-real-time) (%cm-start meter))
                            (* timeout internal-time-units-per-second)))
           :timeout))))

(defun %cert-check (meter)
  (let ((which (%cert-exhausted meter)))
    (when which (throw (%cm-tag meter) which))))

(defun %logged-search (backend cnf assumptions &optional meter)
  "BACKEND-SOLVE on CNF under ASSUMPTIONS with a fresh collector: (values
record sat-p). With METER: checked before each search but the first and before
each decision (an integer :BUDGET stepped with STORE-VALUE, as MINIMIZE's
meter); out of limits it throws to the meter's tag."
  (let ((collector (make-proof-collector)))
    (flet ((run ()
             (if meter
                 (progn
                   (when (plusp (%cm-searches meter)) (%cert-check meter))
                   (incf (%cm-searches meter))
                   (handler-bind ((sat-budget-exceeded
                                    (lambda (c)
                                      (%cert-check meter)
                                      (incf (%cm-used meter))
                                      (store-value (1+ (sat-budget-exceeded-budget c)) c))))
                     (backend-solve backend cnf :assumptions assumptions :budget 0)))
                 (backend-solve backend cnf :assumptions assumptions))))
      (let ((sat (nth-value 1 (%with-proof (collector) (run)))))
        (values (first (proof-records collector)) sat)))))

(defun %require-proof (backend)
  "T when BACKEND logs proofs; else SAT-PROOF-UNSUPPORTED (CONTINUE: NIL)."
  (or (and (member :proof (backend-features backend)) t)
      (restart-case (error 'sat-proof-unsupported :backend backend)
        (continue ()
          :report "Go on without a certificate."
          nil))))

(defun certify-optimum (backend cnf objective literals
                        &key assumptions (encoding :auto) budget timeout)
  "An OPTIMUM-CERTIFICATE for LITERALS as an optimum of OBJECTIVE over CNF
under ASSUMPTIONS, or NIL when a cheaper model exists (certificate.lisp).
BUDGET / TIMEOUT (0.6.1) bound the searches: out of them, (values NIL :BUDGET)
or (values NIL :TIMEOUT)."
  (check-type encoding %encoding)
  (check-type budget (or null (integer 0 *)))
  (check-type timeout (or null (real 0 *)))
  (when (%require-proof backend)
    (let ((meter (and (or budget timeout) (%make-cert-meter budget timeout))))
      (if meter
          (let* ((certificate nil)
                 (which (catch (%cm-tag meter)
                          (setf certificate (%certify-optimum backend cnf objective literals
                                                              assumptions encoding meter))
                          :done)))
            (if (eq which :done) certificate (values nil which)))
          (%certify-optimum backend cnf objective literals assumptions encoding nil)))))

(defun %certify-optimum (backend cnf objective literals assumptions encoding meter)
  (block certify-optimum
    (let ((table (make-hash-table))
          (levels (%objective-levels objective)))
      (dolist (l literals)
        (setf (gethash (abs l) table) (plusp l)))
      (let* ((costs (mapcar (lambda (level) (%literal-cost level table)) levels))
             (proofs
               (loop for level in levels
                     for cost in costs
                     for i from 0
                     collect (when (plusp cost)
                               (let ((bound (copy-cnf cnf)))
                                 (loop for earlier in levels
                                       for c in costs
                                       repeat i
                                       do (cnf-add-pb-at-most bound earlier c :encoding encoding))
                                 (cnf-add-pb-at-most bound level (1- cost) :encoding encoding)
                                 (multiple-value-bind (record sat)
                                     (%logged-search backend bound assumptions meter)
                                   (when sat
                                     (return-from certify-optimum nil))
                                   record))))))
        (make-instance 'optimum-certificate
                       :cnf (copy-cnf cnf)
                       :assumptions (copy-list assumptions)
                       :objective (copy-tree objective)
                       :literals (copy-list literals)
                       :costs costs
                       :encoding encoding
                       :proofs proofs)))))

(defun certify-core (backend cnf inputs core)
  "A CORE-CERTIFICATE for CORE (drawn from the integer assumptions INPUTS) as
an unsat core of CNF, or NIL when CNF under CORE is satisfiable."
  (when (%require-proof backend)
    (multiple-value-bind (record sat) (%logged-search backend cnf core)
      (unless sat
        (make-instance 'core-certificate
                       :cnf (copy-cnf cnf)
                       :inputs (copy-list inputs)
                       :core (copy-list core)
                       :proof record)))))
