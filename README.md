# sat-protocol

Propositional satisfiability for [cl-stack](https://github.com/egao1980/cl-stack): a formula model, CNF conversion (Tseitin), DIMACS read/write, and a CLOS solver protocol with `solve`, `solve-all`, `minimize` (weighted preferences), assumptions, unsat cores and pluggable decision order. Errors are CLHS conditions with restarts.

**Status:** 0.1.0 released (slice L2, Track L); 0.2.0 (slice L2b-1); 0.3.0 (slice L2b-2, incremental sessions); 0.4.0 (proof logging); 0.5.0 (certificates for optima and cores); 0.6.0 (a Quint model of sessions, replayed on every backend; all three [cl-stack#615](https://github.com/egao1980/cl-stack/issues/615)); 0.6.1 (certificate searches bounded by `:budget` / `:timeout`; empty clause under a push in the session replay); 0.7.0 (`minimize` with default arguments runs the same `:linear-bdd` search as with any 0.2 key; the slow 0.1 descent is gone, [#6](https://github.com/egao1980/sat-protocol/issues/6)); 0.7.1 (`:linear-totalizer` with no `:order` decides the given CNF's variables before the totalizer's; no more million-decision refutations on DPLL, [#7](https://github.com/egao1980/sat-protocol/issues/7)); **0.8.0** (the `:bdd` encoding of weighted sums is reduced and takes the lightest operand first: fewer variables, 7 to 19 times faster on knapsacks of 25 items; the CNF and the model picked among equal optima may differ from 0.7, [#26](https://github.com/egao1980/sat-protocol/issues/26)); **0.9.0** (`unsat-core` takes `:budget`: each search of the core gets that many decisions, an element stays unless the rest was proven unsatisfiable within it, [#30](https://github.com/egao1980/sat-protocol/issues/30)). Brief: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md). First backend: [`sat-backend-dpll`](https://github.com/egao1980/sat-backend-dpll). Independent of logic-protocol.

0.2.0 adds cardinality and pseudo-Boolean constraints (`sat-at-most-one`, `sat-exactly-one`, `sat-at-most-k`, `sat-at-least-k`, `sat-pb-at-most` with `:encoding :pairwise | :sequential | :totalizer | :bdd`, and `cnf-add-*` over integer literals), `minimize` strategies (`:linear-bdd`, `:linear-totalizer`, `:stratified`, `:core-guided`), `:budget` / `:timeout` with a best-so-far result `(values model cost optimal-p)`, `:hint`, `:order` / `:phase`, lexicographic objectives `(:lex o1 o2 ...)`, and `backend-final-conflict` (a cheap core). Every 0.1 call keeps its meaning. The exact rules are in the headers of `src/cardinality.lisp`, `src/minimize.lisp` and `src/protocol.lisp`.

0.3.0 adds incremental sessions: one growing set of clauses over one backend, solved and minimised many times under per-call assumptions, at index level.

```lisp
(with-sat-session (s)                         ; :backend, else *sat-backend*
  (destructuring-bind (a b c) (session-add-variables s 3)
    (session-add-clauses s (list (list a b) (list (- a) c)))
    (session-add-clauses s (sat-at-most-one (mapcar #'sat-var (list b c))))
    (session-solve s :assumptions (list a))   ; => (1 -2 3), T
    (session-solve s :assumptions (list a (- c)))   ; => NIL, NIL
    (session-unsat-core s :minimal t)         ; => (1 -3), T
    (session-minimize s (list (cons 2 a) (cons 1 b)))))   ; => (-1 2 -3), 1, T
```

Every call answers as the fresh front-end call on `(session-cnf s)` with the same assumptions would. Clauses only grow; assumptions hold for one call. `session-model` and `session-unsat-core` describe the last answer. The backend GFs `backend-session-open`, `-add-clauses`, `-solve`, `-final-conflict`, `-minimize` and `-close` have default methods that re-solve from scratch, so every backend has sessions. A backend that keeps its own solver state (a stateful session) learns across calls, and `session-minimize` then runs its strategies through that state, with its bounds guarded by selector variables that are retired before it returns. With a `:budget`, a minimisation that has an incumbent signals `sat-budget-reached` (not an error): `use-best`, `continue` or `store-value`; unhandled, it returns the incumbent as `minimize` does. A closed session signals `sat-session-closed`. The rules are in the header of `src/session.lisp`.

## Proofs (0.4.0)

A backend that logs proofs lists `:proof` in `(backend-features backend)`. Give `:proof` to `solve`, `minimize`, `unsat-core` or `make-sat-session`, and every search the backend runs becomes one record: the CNF it saw (after `to-cnf` and the cardinality encodings), its assumptions, its DRAT lines and its answer.

```lisp
(let ((c (make-proof-collector)))
  (solve (read-dimacs #p"php-4-3.cnf") :proof c)        ; => NIL, NIL
  (let ((r (first (proof-records c))))
    (proof-record-status r)                             ; => :UNSAT
    (sat-protocol/conformance:check-unsat-proof
     (proof-record-cnf r) (proof-record-lines r))))      ; => T

(solve formula :proof *standard-output*)                 ; DRAT text, one block per search
```

- Sinks: `make-proof-collector` (records in memory), `make-drat-sink` (DRAT text; a stream given as `:proof` gets one), or your own `proof-sink` with `proof-begin` / `proof-add` / `proof-delete` / `proof-end`.
- `write-drat` / `read-drat` for DRAT text. `proof-record-problem` is the record's CNF plus the assumptions as unit clauses: with `write-drat` of the record it is a DIMACS / DRAT pair for drat-trim and friends.
- A backend without the feature signals `sat-proof-unsupported` (`continue`: no proof).
- Backends: read `*proof-sink*` once per search; when it is non-NIL, `proof-add` each learnt clause and `proof-delete` each dropped one. An UNSAT answer under assumptions ends with the clause of negated assumptions (the empty clause without assumptions). On a stateful session the records are cumulative, so kept learnt clauses must be RUP. The rules are in the header of `src/proof.lisp`.
- `sat-protocol/conformance` has the checkers, written apart from every backend: `check-unsat-proof cnf proof &key assumptions` (forward RUP, RAT on the first literal; `T`, or `(values nil line reason)`), `check-model` and `check-proof-record`. Its proof checks run on any backend with the feature and skip on the others.

## Certificates (0.5.0)

A certificate is a claim plus DRAT proofs anyone can check. On a backend with `:proof`:

```lisp
(multiple-value-bind (model cost optimal-p certificate)
    (minimize formula objective :certificate t)        ; any strategy, plain or :lex
  (sat-protocol/conformance:check-optimum-certificate certificate))   ; => T

(multiple-value-bind (core unsat certificate)
    (unsat-core formula :assumptions as :named ns :certificate t)
  (sat-protocol/conformance:check-core-certificate certificate))      ; => T
```

- Optimum: the model, its cost per level, and per level of positive cost a proof that the problem plus "earlier levels at their optimum, this level at most cost - 1" is UNSAT. The checker recomputes the costs from the model and builds the bound itself with `cnf-add-pb-at-most`.
- Core: the core, the inputs it was drawn from, and a proof that the CNF under the core alone is UNSAT. The checker confirms every core member is an input.
- `certify-optimum` and `certify-core` build them at index level (for backend tests). The certificate runs its own searches (one per level, one per core), whatever strategy found the answer; they never reach the call's `:proof` sink. 0.6.1: `:budget` / `:timeout` bound them too (`certify-optimum` returns `(values nil :budget)` or `(values nil :timeout)` out of limits; `minimize :budget n :timeout s :certificate t` gives them their own `n` decisions and the seconds left, and returns no certificate when they run out) ([#16](https://github.com/egao1980/sat-protocol/issues/16)).
- Trusted: the cardinality encodings (checked exhaustively on small scopes in `sat-protocol/tests`) and the mapping from formulas to CNF. The rules are in the header of `src/certificate.lisp`.
- The conformance tests `minimize-`, `lex-`, `strategy-`, `core-` and `final-conflict-test` check certificates on every logging backend.

## Session model (0.6.0)

A formal model of `sat-session`, and its traces replayed on every backend ([#13](https://github.com/egao1980/sat-protocol/issues/13)).

- `sat-protocol/spec`: one `defspec` ([spec-protocol](https://github.com/egao1980/spec-protocol)) in `tests/spec/session-spec.lisp`. It gives a CLOS class and a Quint module (golden text: `tests/spec/sat-session.qnt`).
- State: a clause stack with push levels, the assumptions and answer of the last solve, its model and core, and what the last read returned. Every answer is brute force over the variables (3 in the instance).
- Actions: `add-clause`, `push-level`, `pop-level`, `solve` (assumptions; any model, any core), `read-model`, `read-core` (`minimal` or not).
- Invariants: the answer is a fresh solve of the active clauses under the assumptions; a model satisfies them; a core is a subset of the assumptions and UNSAT with the active clauses; with no answer there is no model and no core; pop restores exactly the clauses active at the matching push; a read returns the stored model or core.
- The protocol has no push / pop: the replay gives each level a selector variable. A level's clauses carry the selector's negation, a solve assumes the open selectors, and pop adds the unit clause `(-selector)`.
- 0.6.1: the read-back keeps an empty clause added under a push (the unit `(-selector)` of an open level) ([#18](https://github.com/egao1980/sat-protocol/issues/18)).
- 12 frozen `quint run --mbt` traces (30 steps each) live in `tests/conformance/traces/`. `sat-protocol/conformance` replays them on `*sat-backend*` through an MBT driver (`session-driver`, `replay-session-traces`), so each backend's test-op runs them. SAT / UNSAT and the clause stack (read back from `session-cnf`) are compared as they are. Models and cores are checked by evaluation: a model must satisfy the active clauses and assumptions; a core's user literals must be assumptions and UNSAT with the active clauses; after a minimal read the whole core must be minimal over `session-cnf`.
- `sat-protocol/tests` replays them on the stateless default (`reference-backend`) and on `reference-session-backend` (stateful), on the class itself, and checks that a damaged trace diverges. With `quint` on `PATH` it also typechecks, runs the `run` tests, and replays fresh simulations. `(sat-protocol/tests::freeze-session-spec)` rewrites the golden text and the traces.
- TLC, exhaustive (TLC 2.19 on `quint compile --target tlaplus` of `SatSessionTest`): 3 variables, 2 push levels, at most 2 active clauses of width at most 2 (the empty clause included), at most 2 assumptions: 891,984 distinct states, depth 9, every invariant holds (4 min). With at most 3 clauses (the trace instance) TLC passed 6.6 million distinct states without a violation before it was stopped; that bound is for `quint run` and the frozen traces.

## Systems

- `sat-protocol`: formulas (`sat-var`, `sat-and`, ..., constant folding), CNF (`to-cnf`), cardinality constraints, DIMACS, models, the backend GFs and the front ends. No dependencies.
- `sat-protocol/conformance`: the Rove suite every backend runs on itself (`(sat-protocol/conformance:run-conformance backend)`), with `reference-backend`, a test oracle that ports cl-repository's naive search (`:propagate t` adds unit propagation), and the optimisation oracles (brute force, the weighted chain family and its dynamic-programming optimum). 0.3: the session checks (against brute force and the fresh front ends) and `reference-session-backend`, a stateful session over the reference search. 0.4: the proof checkers and proof checks; `(make-instance 'reference-backend :proof t)` logs proofs. 0.5: the certificate checkers. 0.6: the session model's traces and their replay driver.
- `sat-protocol/spec`: the session model (0.6), on `spec-protocol`.
- `sat-protocol/tests`: the protocol's own tests plus the conformance suite on `reference-backend` with unit propagation and proof logging. An optional cross-check runs drat-trim on the reference proofs when it is on `PATH` (or `$SAT_DRAT_TRIM`); otherwise it is skipped. 0.5: the encodings against brute force on every small scope (every bound, up to 6 variables), and the certificate front ends and checkers. 0.6: the session model (see above).

## License

MIT, see [LICENSE](LICENSE).
