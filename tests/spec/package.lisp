;;;; sat-protocol/spec: a formal model of SAT-SESSION (src/session.lisp) as a
;;;; DEFSPEC (spec-protocol). One form gives a CLOS class and a Quint module
;;;; (spec-backend-quint emits it; the golden text is tests/spec/sat-session.qnt).
;;;;
;;;; The model keeps a clause stack with push levels over a few variables and
;;;; brute-forces every answer. Its ITF traces (quint run --mbt) are frozen in
;;;; tests/conformance/traces/ and replayed on every backend by
;;;; sat-protocol/conformance (session-replay.lisp).

(defpackage #:sat-protocol/spec
  (:use #:cl #:spec-protocol)
  (:shadow #:step)
  (:export
   #:sat-session-spec))
