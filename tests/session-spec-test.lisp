(in-package #:sat-protocol/tests)

;;; 0.6: the session model (sat-protocol/spec, tests/spec/session-spec.lisp).
;;; - The golden Quint text is the DEFSPEC's emission.
;;; - The frozen traces replay on the DEFSPEC's own CLOS class (the CLOS and
;;;   Quint projections agree) and, through sat-protocol/conformance, on
;;;   *SAT-BACKEND* (the conformance run) and REFERENCE-SESSION-BACKEND
;;;   (session-protocol-test's second run of the session checks).
;;; - A damaged trace diverges on both.
;;; - With quint on PATH: typecheck, the run tests, and fresh simulations
;;;   checked against the invariants and replayed on both reference backends.
;;; Regenerate the golden text and the traces with FREEZE-SESSION-SPEC; the
;;; bounded TLC check is in the README (Session model).

(defparameter *session-spec-seeds* (loop for i from 1 to 12 collect i)
  "One frozen trace per seed.")

(defparameter *session-spec-steps* 30)

(defun golden-qnt-path ()
  (asdf:system-relative-pathname "sat-protocol" "tests/spec/sat-session.qnt"))

(defun session-spec ()
  (spec-protocol:find-spec 'sat-protocol/spec:sat-session-spec))

(defun read-file-string (path)
  (with-open-file (in path :external-format :utf-8)
    (let* ((text (make-string (file-length in)))
           (n (read-sequence text in)))
      (subseq text 0 n))))

(defun simulate-session-spec (seed &key (n-traces 1) (steps *session-spec-steps*))
  "A quint simulation of the model under every invariant: the SPEC-RESULT."
  (spec-protocol:simulate 'sat-protocol/spec:sat-session-spec
                          :invariants :all
                          :seed seed :n-traces n-traces :max-samples n-traces
                          :max-steps steps))

(defun freeze-session-spec ()
  "Write the golden Quint text and one trace per *SESSION-SPEC-SEEDS* (quint on PATH)."
  (with-open-file (out (golden-qnt-path) :direction :output :if-exists :supersede
                                         :external-format :utf-8)
    (write-string (spec-backend-quint:emit-to-string (session-spec)) out))
  (let ((dir (asdf:system-relative-pathname "sat-protocol" "tests/conformance/traces/")))
    (ensure-directories-exist dir)
    (dolist (seed *session-spec-seeds*)
      (let ((result (simulate-session-spec seed)))
        (assert (eq :ok (spec-protocol:result-status result)) ()
                "seed ~a: ~a" seed (spec-protocol:result-errors result))
        (spec-protocol.itf:write-itf (first (spec-protocol:result-traces result))
                                     (merge-pathnames (format nil "session-~2,'0d.itf.json" seed) dir))))))

(defun damaged-trace (trace)
  "A copy of TRACE with the first SAT answer turned to UNSAT."
  (let ((done nil))
    (make-instance
     'spec-protocol.itf:itf-trace
     :meta (spec-protocol.itf:trace-meta trace)
     :vars (spec-protocol.itf:trace-vars trace)
     :states (loop for s in (spec-protocol.itf:trace-states trace)
                   collect (let ((values (make-hash-table :test #'equal)))
                             (maphash (lambda (k v) (setf (gethash k values) v))
                                      (spec-protocol.itf:state-values s))
                             (when (and (not done) (eq :sat (gethash "answer" values)))
                               (setf (gethash "answer" values) :unsat done t))
                             (make-instance 'spec-protocol.itf:itf-state
                                            :index (spec-protocol.itf:state-index s)
                                            :meta (spec-protocol.itf:state-meta s)
                                            :values values))))))

(defun clos-replays (traces)
  "How many of TRACES replay to the end on the DEFSPEC's CLOS class."
  (let ((driver (spec-protocol.mbt:make-clos-driver 'sat-protocol/spec:sat-session-spec)))
    (count :ok (mapcar (lambda (tr) (nth-value 1 (spec-protocol.mbt:replay-trace driver tr)))
                       traces))))

(defun diverges-p (fn)
  (handler-case (progn (funcall fn) nil)
    (spec-protocol:spec-conformance-divergence () t)))

;;; ------------------------------------------------------------------ tests

(deftest session-spec-golden-qnt
  (ok (string= (read-file-string (golden-qnt-path))
               (spec-backend-quint:emit-to-string (session-spec)))
      "tests/spec/sat-session.qnt is the DEFSPEC's emission (FREEZE-SESSION-SPEC)"))

(deftest session-spec-frozen-traces
  (let ((traces (read-session-traces)))
    (ok (= (length *session-spec-seeds*) (length traces)) "one trace per seed")
    (ok (every (lambda (tr) (< 20 (length (spec-protocol.itf:trace-states tr)))) traces)
        "every trace has its steps")
    (let ((actions (remove-duplicates
                    (loop for tr in traces
                          append (mapcar #'spec-protocol.itf:state-action-taken
                                         (rest (spec-protocol.itf:trace-states tr))))
                    :test #'equal))
          (answers (remove-duplicates
                    (loop for tr in traces
                          append (loop for s in (spec-protocol.itf:trace-states tr)
                                       collect (spec-protocol.itf:state-value s "answer"))))))
      (ok (subsetp '("addClause" "pushLevel" "popLevel" "solve" "readModel" "readCore") actions
                   :test #'string=)
          "every action is taken")
      (ok (subsetp '(:sat :unsat) answers) "both answers occur"))
    (ok (= (length traces) (clos-replays traces))
        "the CLOS projection follows every trace")))

(deftest session-spec-damaged-trace-diverges
  (let* ((traces (read-session-traces))
         (trace (find-if (lambda (tr)
                           (some (lambda (s) (eq :sat (spec-protocol.itf:state-value s "answer")))
                                 (spec-protocol.itf:trace-states tr)))
                         traces))
         (bad (damaged-trace trace)))
    (ok (diverges-p (lambda () (clos-replays (list bad)))) "the CLOS projection")
    (ok (diverges-p (lambda () (replay-session-traces :backend (make-instance 'reference-backend)
                                                      :traces (list bad))))
        "a stateless session")
    (ok (diverges-p (lambda () (replay-session-traces
                                :backend (make-instance 'reference-session-backend)
                                :traces (list bad))))
        "a stateful session")))

(deftest session-spec-quint
  (if (not (spec-backend-quint:quint-available-p))
      (skip "quint is not on PATH")
      (progn
        (ok (eq :ok (spec-protocol:result-status (spec-protocol:typecheck 'sat-protocol/spec:sat-session-spec)))
            "typecheck")
        (ok (eq :ok (spec-protocol:result-status (spec-protocol:run-tests 'sat-protocol/spec:sat-session-spec)))
            "the run tests")
        (let* ((result (simulate-session-spec 1000 :n-traces 4))
               (traces (spec-protocol:result-traces result)))
          (ok (eq :ok (spec-protocol:result-status result)) "no invariant violated")
          (ok (= 4 (length traces)))
          (ok (= 4 (clos-replays traces)) "the CLOS projection")
          (ok (= 4 (replay-session-traces :backend (make-instance 'reference-backend :propagate t)
                                          :traces traces))
              "a stateless session")
          (ok (= 4 (replay-session-traces :backend (make-instance 'reference-session-backend :propagate t)
                                          :traces traces))
              "a stateful session")))))

(deftest session-driver-empty-clause-under-push
  ;; sat-protocol#18: an empty clause added at level i is the unit (-s_i) in
  ;; SESSION-CNF; the read-back puts an empty set at level i.
  (let* ((driver (make-session-driver (make-instance 'reference-session-backend :propagate t)))
         (sut (spec-protocol.mbt:mbt-init driver nil)))
    (unwind-protect
         (progn
           (spec-protocol.mbt:mbt-apply driver sut "pushLevel" '() nil)
           (spec-protocol.mbt:mbt-apply driver sut "addClause" (list (cons :clause (spec-protocol:make-set))) nil)
           (let ((stack (sat-protocol/conformance::%observed-stack sut 1)))
             (ok (zerop (spec-protocol:set-size (spec-protocol:map-get stack 0))) "level 0: nothing")
             (ok (spec-protocol:spec-equal (spec-protocol:make-set (spec-protocol:make-set))
                         (spec-protocol:map-get stack 1))
                 "level 1: the empty clause"))
           (spec-protocol.mbt:mbt-apply driver sut "popLevel" '() nil)
           (let ((stack (sat-protocol/conformance::%observed-stack sut 1)))
             (ok (zerop (spec-protocol:set-size (spec-protocol:map-get stack 1)))
                 "popped: the pop unit is left out")))
      (close-driver-sessions driver))))

(deftest session-spec-quint-empty-clause-seed
  ;; sat-protocol#18: seed 2026 adds the empty clause at depth 2.
  (if (not (spec-backend-quint:quint-available-p))
      (skip "quint is not on PATH")
      (let ((traces (spec-protocol:result-traces (simulate-session-spec 2026 :n-traces 3))))
        (ok (= 3 (replay-session-traces :backend (make-instance 'reference-session-backend :propagate t)
                                        :traces traces))
            "every trace replays on a stateful session"))))
