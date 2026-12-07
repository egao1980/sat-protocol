(in-package #:sat-protocol/conformance)

;;; 0.6: the session model's traces on *SAT-BACKEND*.
;;;
;;; sat-protocol/spec models SAT-SESSION (tests/spec/session-spec.lisp, a
;;; DEFSPEC emitted to Quint). `quint run --mbt` traces of that model are frozen
;;; in tests/conformance/traces/session-*.itf.json; SESSION-DRIVER replays them
;;; on a real session (spec-protocol.mbt), step by step.
;;;
;;; Mapping (the protocol has no push / pop of its own):
;;; - the model's variables 1..+SPEC-VARS+ are the session's first user variables;
;;; - push-level allocates a selector variable (SESSION-ADD-VARIABLES 1);
;;;   a clause added at level i > 0 goes in with the negation of level i's
;;;   selector; solve assumes the user assumptions, then every open selector;
;;;   pop-level adds the unit clause (-selector);
;;; - read-model is SESSION-MODEL, read-core SESSION-UNSAT-CORE (:MINIMAL).
;;;
;;; Compared per variable: answer (SAT / UNSAT of the last SESSION-SOLVE),
;;; depth, assumed, and the clause stack as read back from SESSION-CNF. The
;;; model and the core are compared by evaluation, since backends may pick
;;; other ones: a model must satisfy the active clauses and the assumptions; a
;;; core's user literals must be assumptions, its other literals open selectors,
;;; and the active clauses plus its user literals must be unsatisfiable. After
;;; read-core :minimal, the whole core (selectors included) must be minimal
;;; over SESSION-CNF. With no answer, both readers must answer (values NIL NIL).

(defconstant +spec-vars+ 3
  "The model's variables (the SatSessionTest instance: vars = 1..3).")

(defun session-trace-files ()
  "The frozen session traces, in name order."
  (sort (directory (merge-pathnames "session-*.itf.json"
                                    (asdf:system-relative-pathname "sat-protocol" "tests/conformance/traces/")))
        #'string< :key #'namestring))

(defun read-session-traces ()
  (mapcar #'spec-protocol.itf:read-itf (session-trace-files)))

;;; ------------------------------------------------------------------ the SUT

(defstruct (replay-sut (:constructor %make-replay-sut (session)))
  session
  (selectors '())          ; open selectors, innermost first
  (answer :unknown)        ; of the last SESSION-SOLVE, cleared by changes
  (assumed '())            ; user assumptions of the last SESSION-SOLVE
  (read :no-read)          ; what the last read action returned
  (read-minimal nil))      ; that read was SESSION-UNSAT-CORE :MINIMAL T

(defclass session-driver (spec-protocol.mbt:mbt-driver)
  ((backend :initarg :backend :initform nil :reader driver-backend)
   (sut :initform nil :accessor driver-sut)
   (state :initform nil :accessor driver-state)
   (suts :initform '() :accessor driver-suts))
  (:documentation "Replays sat-protocol/spec traces on a session of BACKEND (else *SAT-BACKEND*)."))

(defun make-session-driver (&optional backend)
  (make-instance 'session-driver :backend backend))

(defun close-driver-sessions (driver)
  (dolist (sut (driver-suts driver))
    (close-session (replay-sut-session sut)))
  (setf (driver-suts driver) '()))

;;; ------------------------------------------------------- values both ways

(defun set->list (set)
  (sort (copy-list (spec-protocol:set-elements set)) #'<))

(defun ints->set (literals)
  (apply #'spec-protocol:make-set literals))

(defun trace-active (state)
  "The active clauses (lists) of an ITF state: levels 0..depth of the stack."
  (let ((stack (spec-protocol.itf:state-value state "stack"))
        (depth (spec-protocol.itf:state-value state "depth")))
    (remove-duplicates
     (loop for i from 0 to depth
           append (mapcar #'set->list (spec-protocol:set-elements (spec-protocol:map-get stack i))))
     :test #'equal)))

(defun trace-assumed (state)
  (set->list (spec-protocol.itf:state-value state "assumed")))

(defun spec-vars ()
  (loop for v from 1 to +spec-vars+ collect v))

(defun model-ok-p (true-vars state)
  "TRUE-VARS (a list of the model's true variables) satisfies STATE's active
clauses and assumptions."
  (let ((model (loop for v in (spec-vars) collect (if (member v true-vars) v (- v)))))
    (model-satisfies-p model (trace-active state) (trace-assumed state))))

(defun user-core-ok-p (sut core state)
  "CORE (the session's literals) is user assumptions plus open selectors, and
the active clauses plus its user literals are unsatisfiable."
  (let ((user (remove-if-not (lambda (l) (<= (abs l) +spec-vars+)) core))
        (rest (remove-if (lambda (l) (<= (abs l) +spec-vars+)) core)))
    (and (subsetp user (trace-assumed state))
         (subsetp rest (replay-sut-selectors sut))
         (not (brute-sat-over-p (trace-active state) (spec-vars) user)))))

(defun full-core-minimal-p (sut core)
  "CORE is minimal over every clause of SESSION-CNF."
  (let* ((session (replay-sut-session sut))
         (cnf (session-cnf session)))
    (core-minimal-p core (cnf-clauses cnf)
                    (loop for v from 1 to (session-variable-count session) collect v))))

;;; ----------------------------------------------------------- the driver

(defmethod spec-protocol.mbt:mbt-init ((d session-driver) state)
  (let* ((session (make-sat-session :backend (or (driver-backend d) *sat-backend*)))
         (sut (%make-replay-sut session)))
    (session-add-variables session +spec-vars+)
    (push sut (driver-suts d))
    (setf (driver-sut d) sut
          (driver-state d) state)
    sut))

(defun %clear (sut)
  (setf (replay-sut-answer sut) :unknown
        (replay-sut-read sut) :no-read
        (replay-sut-read-minimal sut) nil))

(defun %pick (picks name)
  (let ((cell (assoc name picks)))
    (unless cell
      (error 'spec-protocol:spec-error :message (format nil "trace step has no pick ~(~a~)" name)))
    (cdr cell)))

(defmethod spec-protocol.mbt:mbt-apply ((d session-driver) sut action picks state)
  (setf (driver-state d) state)
  (let ((session (replay-sut-session sut)))
    (cond
      ((string= action "addClause")
       (let* ((clause (set->list (%pick picks :clause)))
              (selector (first (replay-sut-selectors sut))))
         (session-add-clauses session (list (if selector (append clause (list (- selector))) clause)))
         (%clear sut)))
      ((string= action "pushLevel")
       (push (first (session-add-variables session 1)) (replay-sut-selectors sut))
       (%clear sut))
      ((string= action "popLevel")
       (session-add-clauses session (list (list (- (pop (replay-sut-selectors sut))))))
       (%clear sut))
      ((string= action "solve")
       (let ((assumptions (set->list (%pick picks :assumptions))))
         (setf (replay-sut-answer sut)
               (if (nth-value 1 (session-solve session :assumptions
                                               (append assumptions (reverse (replay-sut-selectors sut)))))
                   :sat :unsat)
               (replay-sut-assumed sut) assumptions
               (replay-sut-read sut) :no-read
               (replay-sut-read-minimal sut) nil)))
      ((string= action "readModel")
       (multiple-value-bind (model found) (session-model session)
         (setf (replay-sut-read sut)
               (if found (cons :model-read (remove-if-not #'plusp (subseq model 0 +spec-vars+))) :no-model)
               (replay-sut-read-minimal sut) nil)))
      ((string= action "readCore")
       (let ((minimal (%pick picks :minimal)))
         (multiple-value-bind (core found) (session-unsat-core session :minimal minimal)
           (setf (replay-sut-read sut) (if found (cons :core-read core) :no-core)
                 (replay-sut-read-minimal sut) (and minimal t)))))
      (t (error 'spec-protocol:spec-error :message (format nil "unmapped session action ~a" action))))))

(defun %observed-stack (sut max-depth)
  "Level -> clauses, read back from SESSION-CNF: a clause without a selector
literal is level 0, one with the negation of open selector i is level i (the
selector dropped; the unit (-s_i) is the empty clause at level i); popped
levels and pop units are left out."
  (let* ((open (reverse (replay-sut-selectors sut)))       ; level 1 first
         (levels (make-array (1+ max-depth) :initial-element '())))
    (dolist (clause (cnf-clauses (session-cnf (replay-sut-session sut))))
      (let ((selector-lits (remove-if (lambda (l) (<= (abs l) +spec-vars+)) clause)))
        (cond ((null selector-lits) (push clause (aref levels 0)))
              ((and (= 1 (length selector-lits)) (minusp (first selector-lits))
                    (member (- (first selector-lits)) open))
               (push (remove (first selector-lits) clause)
                     (aref levels (1+ (position (- (first selector-lits)) open))))))))
    (apply #'spec-protocol:make-map
           (loop for i from 0 to max-depth
                 collect (cons i (apply #'spec-protocol:make-set
                                        (mapcar (lambda (c) (ints->set (remove-duplicates c)))
                                                (aref levels i))))))))

(defmethod spec-protocol.mbt:mbt-observe ((d session-driver) sut)
  (let* ((session (replay-sut-session sut))
         (max-depth (1- (spec-protocol:set-size
                         (spec-protocol:map-keys (spec-protocol.itf:state-value (driver-state d) "stack"))))))
    `(("answer" . ,(replay-sut-answer sut))
      ("depth" . ,(length (replay-sut-selectors sut)))
      ("assumed" . ,(ints->set (replay-sut-assumed sut)))
      ("stack" . ,(%observed-stack sut max-depth))
      ("model" . ,(multiple-value-bind (model found) (session-model session)
                    (if found model :none)))
      ("core" . ,(multiple-value-bind (core found) (session-unsat-core session)
                   (if found core :none)))
      ("lastRead" . ,(replay-sut-read sut)))))

(defmethod spec-protocol.mbt:mbt-compare ((d session-driver) variable expected actual)
  (let ((state (driver-state d))
        (sut (driver-sut d)))
    (flet ((answer () (spec-protocol.itf:state-value state "answer")))
      (cond
        ((string= variable "model")
         (if (eq (answer) :sat)
             (and (listp actual)
                  (model-ok-p (remove-if-not #'plusp (subseq actual 0 +spec-vars+)) state))
             (eq actual :none)))
        ((string= variable "core")
         (if (eq (answer) :unsat)
             (and (listp actual) (user-core-ok-p sut actual state))
             (eq actual :none)))
        ((string= variable "lastRead")
         (let ((tag (spec-protocol:variant-label expected)))
           (and (eq tag (spec-protocol:variant-label actual))
                (case tag
                  (:model-read (model-ok-p (cdr actual) state))
                  (:core-read (and (user-core-ok-p sut (cdr actual) state)
                                   (or (not (replay-sut-read-minimal sut))
                                       (full-core-minimal-p sut (cdr actual)))))
                  (t t)))))
        (t (call-next-method))))))

;;; ----------------------------------------------------------------- checks

(defun replay-session-traces (&key (backend *sat-backend*) (traces (read-session-traces)))
  "Replay TRACES on sessions of BACKEND. Returns the number of traces that
replayed to the end; a divergence is signalled (SPEC-CONFORMANCE-DIVERGENCE)."
  (let ((driver (make-session-driver backend)))
    (unwind-protect
         (loop for trace in traces
               count (eq :ok (nth-value 1 (spec-protocol.mbt:replay-trace driver trace))))
      (close-driver-sessions driver))))

(define-session-check session-model-traces-replay
  (let ((traces (read-session-traces)))
    (ok (<= 10 (length traces)) "the frozen traces are there")
    (ok (= (length traces)
           (handler-case (replay-session-traces :traces traces)
             (spec-protocol:spec-conformance-divergence (c)
               (format t "~&divergence: ~a~%" c)
               -1)))
        "every trace replays on *SAT-BACKEND*")))
