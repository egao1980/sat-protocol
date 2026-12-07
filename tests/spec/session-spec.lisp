(in-package #:sat-protocol/spec)

;;; The session as the user sees it: a stack of clause levels (level 0 at the
;;; bottom), per-call assumptions, and the last answer with its model and core.
;;;
;;; - Variables are VARS (1..n); a literal is +v / -v; a clause is a set of
;;;   literals (the empty clause included); an assignment is the set of true
;;;   variables. Every answer is brute force over VARS.
;;; - Push opens a level, pop drops the top level and every clause added there.
;;;   The protocol has no push / pop of its own: a level is a selector variable
;;;   (SESSION-ADD-VARIABLES), the level's clauses carry its negation, solving
;;;   assumes the open selectors, and pop adds the unit clause (-selector). The
;;;   replay driver (sat-protocol/conformance, session-replay.lisp) does that.
;;; - Adding a clause, push and pop clear the last answer, as
;;;   SESSION-ADD-CLAUSES and SESSION-ADD-VARIABLES clear SESSION-MODEL and
;;;   SESSION-UNSAT-CORE.
;;; - Backends may answer with any model and any core: the spec picks them
;;;   nondeterministically among the valid ones, and the replay compares them
;;;   by evaluation.

(defspec sat-session-spec
    (:module "SatSession"
     :instance ("SatSessionTest" (vars (set 1 2 3)) (max-depth 2) (max-clauses 3)
                                 (max-width 2) (max-assumptions 2))
     :doc "SAT-SESSION: clause levels, assumptions, answers, models and cores.")
  (const vars (set int))
  (const max-depth int)
  (const max-clauses int)
  (const max-width int)
  (const max-assumptions int)

  (type answer (or :unknown :sat :unsat))
  (type reading (or :no-read (model-read (set int)) :no-model (core-read (set int)) :no-core))

  ;; level -> the clauses added at that level, for every level 0..max-depth
  (var stack (map int (set (set int))))
  (var depth int)
  ;; level -> the active clauses when the level was pushed
  (var snapshots (map int (set (set int))))
  (var answer answer)
  (var assumed (set int))
  (var model (set int))
  (var core (set int))
  (var last-read reading)

  ;; ------------------------------------------------------------ brute force
  (pure-def subsets ((s (set int)))
    (:returns (set (set int)))
    (fold s (set (set)) (lambda (acc x) (union acc (map acc (lambda (a) (union a (set x))))))))
  (pure-def lit-true ((a (set int)) (l int))
    (:returns bool)
    (if (> l 0) (in l a) (not (in (- 0 l) a))))
  (pure-def satisfied ((a (set int)) (clauses (set (set int))) (lits (set int)))
    (:returns bool)
    (and (forall clauses (lambda (c) (exists c (lambda (l) (lit-true a l)))))
         (forall lits (lambda (l) (lit-true a l)))))
  (val literals (union vars (map vars (lambda (v) (- 0 v)))))
  (val assignments (subsets vars))
  (def models ((clauses (set (set int))) (lits (set int)))
    (:returns (set (set int)))
    (filter assignments (lambda (a) (satisfied a clauses lits))))
  (def satisfiable ((clauses (set (set int))) (lits (set int)))
    (:returns bool)
    (exists assignments (lambda (a) (satisfied a clauses lits))))
  (def cores ((clauses (set (set int))) (lits (set int)))
    (:returns (set (set int)))
    (filter (subsets lits) (lambda (k) (not (satisfiable clauses k)))))
  (def minimal-p ((clauses (set (set int))) (k (set int)))
    (:returns bool)
    (and (not (satisfiable clauses k))
         (forall k (lambda (l) (satisfiable clauses (exclude k (set l)))))))
  (val clause-pool
    (filter (subsets literals)
            (lambda (c) (and (<= (size c) max-width)
                             (forall c (lambda (l) (not (in (- 0 l) c))))))))
  (val assumption-pool
    (filter (subsets literals) (lambda (s) (<= (size s) max-assumptions))))
  (val levels (to 0 max-depth))
  (val active
    (fold (filter levels (lambda (i) (<= i depth))) (set)
          (lambda (acc i) (union acc (get stack i)))))
  (def below ((level int))
    (:returns (set (set int)))
    (fold (filter levels (lambda (i) (< i level))) (set)
          (lambda (acc i) (union acc (get stack i)))))

  ;; ---------------------------------------------------------------- actions
  (action init
    (setf stack (map-of ((i levels)) (set))
          depth 0
          snapshots (map-of ((i levels)) (set))
          answer :unknown
          assumed (set)
          model (set)
          core (set)
          last-read :no-read))

  (action add-clause ((clause (set int)))
    (:returns bool)
    (:requires (in clause clause-pool))
    (:guard (< (size active) max-clauses))
    (:ensures (in clause active))
    (setf stack (put stack depth (union (get stack depth) (set clause)))
          answer :unknown model (set) core (set) last-read :no-read))

  (action push-level
    (:guard (< depth max-depth))
    (:ensures (= active (old active)))
    (setf depth (+ depth 1)
          snapshots (put snapshots (+ depth 1) active)
          answer :unknown model (set) core (set) last-read :no-read))

  (action pop-level
    (:guard (> depth 0))
    (:ensures (= active (old (get snapshots depth))))
    (setf depth (- depth 1)
          stack (put stack depth (set))
          snapshots (put snapshots depth (set))
          answer :unknown model (set) core (set) last-read :no-read))

  ;; One SESSION-SOLVE under ASSUMPTIONS. M: the model when satisfiable (else
  ;; the empty set); K: a core when not (else the empty set).
  (action solve ((assumptions (set int)) (m (set int)) (k (set int)))
    (:returns bool)
    (:requires (in assumptions assumption-pool))
    (:guard (if (satisfiable active assumptions)
                (and (satisfied m active assumptions) (= k (set)))
                (and (= m (set)) (subseteq k assumptions) (not (satisfiable active k)))))
    (setf answer (if (satisfiable active assumptions) :sat :unsat)
          assumed assumptions
          model m
          core k
          last-read :no-read))

  (action read-model
    (setf last-read (if (= answer :sat) (model-read model) :no-model)))

  ;; SESSION-UNSAT-CORE; MINIMAL T makes the stored core minimal first (K).
  (action read-core ((minimal bool) (k (set int)))
    (:returns bool)
    (:guard (if (and (= answer :unsat) minimal)
                (and (subseteq k core) (minimal-p active k))
                (= k core)))
    (setf core k
          last-read (if (= answer :unsat) (core-read k) :no-core)))

  ;; ------------------------------------------------------------- invariants
  (invariant answer-is-fresh-solve
    (and (implies (= answer :sat) (satisfiable active assumed))
         (implies (= answer :unsat) (not (satisfiable active assumed)))))
  (invariant model-satisfies
    (implies (= answer :sat) (satisfied model active assumed)))
  (invariant core-is-unsat-subset
    (implies (= answer :unsat) (and (subseteq core assumed) (not (satisfiable active core)))))
  (invariant cleared-without-answer
    (implies (= answer :unknown) (and (= model (set)) (= core (set)))))
  (invariant pop-restores
    (forall levels (lambda (i) (and (implies (and (>= i 1) (<= i depth)) (= (get snapshots i) (below i)))
                                    (implies (> i depth) (= (get stack i) (set)))))))
  (invariant read-agrees
    (match last-read
      ((model-read m) (and (= answer :sat) (= m model)))
      ((core-read k) (and (= answer :unsat) (= k core)))
      (:no-model (/= answer :sat))
      (:no-core (/= answer :unsat))
      (_ t)))

  (:spec-only
   (action step
     (any
      (nondet (clause (one-of clause-pool)) (add-clause clause))
      (push-level)
      (pop-level)
      (nondet (assumptions (one-of assumption-pool))
        (nondet (m (one-of (if (satisfiable active assumptions) (models active assumptions) (set (set)))))
          (nondet (k (one-of (if (satisfiable active assumptions) (set (set)) (cores active assumptions))))
            (solve assumptions m k))))
      (read-model)
      (nondet (minimal (one-of (set t nil)))
        (nondet (k (one-of (if (and (= answer :unsat) minimal)
                               (filter (subsets core) (lambda (c) (minimal-p active c)))
                               (set core))))
          (read-core minimal k)))))
   (run push-pop-test
     (expect (then (then (then (then init (add-clause (set 1))) (push-level)) (add-clause (set -1)))
                   (pop-level))
             (= active (set (set 1)))))))
