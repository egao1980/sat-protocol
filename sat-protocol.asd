(defsystem "sat-protocol"
  :version "0.9.0"
  :description "Propositional formulas, CNF (Tseitin), cardinality and pseudo-Boolean constraints, solve / solve-all / minimize (strategies, budgets, lexicographic objectives), unsat cores, incremental sessions, DIMACS, DRAT proof logging and certificates for optima and cores behind a CLOS SAT solver protocol (stack-sat)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ()
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "conditions")
               (:file "formula")
               (:file "cnf")
               (:file "cardinality")
               (:file "dimacs")
               ;; 0.4 (proofs): sinks, records, DRAT
               (:file "proof")
               (:file "model")
               (:file "protocol")
               (:file "minimize")
               ;; 0.3 (L2b-2)
               (:file "session")
               ;; 0.4: proof records around the backend GFs
               (:file "proof-search")
               ;; 0.5: certificates for optima and cores
               (:file "certificate"))
  :in-order-to ((test-op (test-op "sat-protocol/tests"))))

;;; The backend conformance suite. Backend test systems depend on it and run
;;; it with their backend (sat-protocol/conformance:run-conformance).
(defsystem "sat-protocol/conformance"
  :depends-on ("sat-protocol" (:version "rove" "0.15.1")
               ;; 0.6: ITF trace replay (session-replay.lisp)
               (:version "spec-protocol" "0.2.1") "json-backend-jzon")
  :pathname "tests/conformance"
  :serial t
  :components ((:file "package")
               (:file "reference")
               (:file "optimum")
               ;; 0.4 proof checkers, 0.5 certificate checkers (the tests below use them)
               (:file "proof-check")
               (:file "certificate-check")
               (:file "solve-test")
               (:file "solve-all-test")
               (:file "minimize-test")
               (:file "core-test")
               (:file "order-hook-test")
               (:file "budget-test")
               ;; 0.2 (L2b-1)
               (:file "strategy-test")
               (:file "lex-test")
               (:file "minimize-budget-test")
               (:file "chain-test")
               (:file "final-conflict-test")
               ;; 0.3 (L2b-2)
               (:file "session-reference")
               (:file "session-test")
               ;; 0.4 (proofs)
               (:file "proof-test")
               ;; 0.6: the session model's frozen traces on *SAT-BACKEND*
               (:file "session-replay")))

;;; 0.6: the formal model of SAT-SESSION (a DEFSPEC; Quint text by
;;; spec-backend-quint). Its traces are frozen in tests/conformance/traces/.
(defsystem "sat-protocol/spec"
  ;; spec-protocol 0.2.0 loses a trace's picks when nobody interned their keywords (#24)
  :depends-on ((:version "spec-protocol" "0.2.1"))
  :pathname "tests/spec"
  :serial t
  :components ((:file "package")
               (:file "session-spec")))

(defsystem "sat-protocol/tests"
  :depends-on ("sat-protocol" "sat-protocol/conformance"
               (:version "rove" "0.15.1") (:version "rove-fixtures" "0.1.2")
               ;; the optional drat-trim cross-check runs it
               "process-backend-uiop"
               ;; 0.6: the session model (emit, simulate, verify, replay)
               "sat-protocol/spec" (:version "spec-backend-quint" "0.2.2") "json-backend-jzon")
  :pathname "tests"
  :serial t
  :components ((:file "package")
               (:file "formula-test")
               (:file "cnf-test")
               (:file "dimacs-test")
               (:file "backend-test")
               ;; 0.2 (L2b-1)
               (:file "cardinality-test")
               (:file "minimize-protocol-test")
               ;; 0.3 (L2b-2)
               (:file "session-protocol-test")
               ;; 0.4 (proofs)
               (:file "proof-protocol-test")
               ;; 0.5 (certificates)
               (:file "certificate-test")
               ;; 0.6 (session model)
               (:file "session-spec-test"))
  :perform (test-op (o c)
                    (unless (symbol-call :sat-protocol/tests :run-with-reference-backend)
                      (error "tests failed for ~A" (component-name c)))))
