module SatSession {
  const vars: Set[int]
  const maxDepth: int
  const maxClauses: int
  const maxWidth: int
  const maxAssumptions: int
  type Answer = Unknown | Sat | Unsat
  type Reading = NoRead | ModelRead(Set[int]) | NoModel | CoreRead(Set[int]) | NoCore
  var stack: (int -> Set[Set[int]])
  var depth: int
  var snapshots: (int -> Set[Set[int]])
  var answer: Answer
  var assumed: Set[int]
  var model: Set[int]
  var core: Set[int]
  var lastRead: Reading
  pure def subsets(s: Set[int]): Set[Set[int]] = s.fold(Set(Set()), ((acc, x) => acc.union(acc.map((a => a.union(Set(x)))))))
  pure def litTrue(a: Set[int], l: int): bool = (if ((l > 0)) l.in(a) else not((0 - l).in(a)))
  pure def satisfied(a: Set[int], clauses: Set[Set[int]], lits: Set[int]): bool = (clauses.forall((c => c.exists((l => litTrue(a, l))))) and lits.forall((l => litTrue(a, l))))
  val literals = vars.union(vars.map((v => (0 - v))))
  val assignments = subsets(vars)
  def models(clauses: Set[Set[int]], lits: Set[int]): Set[Set[int]] = assignments.filter((a => satisfied(a, clauses, lits)))
  def satisfiable(clauses: Set[Set[int]], lits: Set[int]): bool = assignments.exists((a => satisfied(a, clauses, lits)))
  def cores(clauses: Set[Set[int]], lits: Set[int]): Set[Set[int]] = subsets(lits).filter((k => not(satisfiable(clauses, k))))
  def minimalP(clauses: Set[Set[int]], k: Set[int]): bool = (not(satisfiable(clauses, k)) and k.forall((l => satisfiable(clauses, k.exclude(Set(l))))))
  val clausePool = subsets(literals).filter((c => ((c.size() <= maxWidth) and c.forall((l => not((0 - l).in(c)))))))
  val assumptionPool = subsets(literals).filter((s => (s.size() <= maxAssumptions)))
  val levels = 0.to(maxDepth)
  val active = levels.filter((i => (i <= depth))).fold(Set(), ((acc, i) => acc.union(stack.get(i))))
  def below(level: int): Set[Set[int]] = levels.filter((i => (i < level))).fold(Set(), ((acc, i) => acc.union(stack.get(i))))
  action init = all {
    stack' = levels.mapBy((i => Set())),
    depth' = 0,
    snapshots' = levels.mapBy((i => Set())),
    answer' = Unknown,
    assumed' = Set(),
    model' = Set(),
    core' = Set(),
    lastRead' = NoRead,
  }
  action addClause(clause: Set[int]): bool = all {
    clause.in(clausePool),
    (active.size() < maxClauses),
    stack' = stack.set(depth, stack.get(depth).union(Set(clause))),
    answer' = Unknown,
    model' = Set(),
    core' = Set(),
    lastRead' = NoRead,
    depth' = depth,
    snapshots' = snapshots,
    assumed' = assumed,
  }
  action pushLevel = all {
    (depth < maxDepth),
    depth' = (depth + 1),
    snapshots' = snapshots.set((depth + 1), active),
    answer' = Unknown,
    model' = Set(),
    core' = Set(),
    lastRead' = NoRead,
    stack' = stack,
    assumed' = assumed,
  }
  action popLevel = all {
    (depth > 0),
    depth' = (depth - 1),
    stack' = stack.set(depth, Set()),
    snapshots' = snapshots.set(depth, Set()),
    answer' = Unknown,
    model' = Set(),
    core' = Set(),
    lastRead' = NoRead,
    assumed' = assumed,
  }
  action solve(assumptions: Set[int], m: Set[int], k: Set[int]): bool = all {
    assumptions.in(assumptionPool),
    (if (satisfiable(active, assumptions)) (satisfied(m, active, assumptions) and (k == Set())) else ((m == Set()) and k.subseteq(assumptions) and not(satisfiable(active, k)))),
    answer' = (if (satisfiable(active, assumptions)) Sat else Unsat),
    assumed' = assumptions,
    model' = m,
    core' = k,
    lastRead' = NoRead,
    stack' = stack,
    depth' = depth,
    snapshots' = snapshots,
  }
  action readModel = all {
    lastRead' = (if ((answer == Sat)) ModelRead(model) else NoModel),
    stack' = stack,
    depth' = depth,
    snapshots' = snapshots,
    answer' = answer,
    assumed' = assumed,
    model' = model,
    core' = core,
  }
  action readCore(minimal: bool, k: Set[int]): bool = all {
    (if (((answer == Unsat) and minimal)) (k.subseteq(core) and minimalP(active, k)) else (k == core)),
    core' = k,
    lastRead' = (if ((answer == Unsat)) CoreRead(k) else NoCore),
    stack' = stack,
    depth' = depth,
    snapshots' = snapshots,
    answer' = answer,
    assumed' = assumed,
    model' = model,
  }
  val answerIsFreshSolve = ((answer == Sat).implies(satisfiable(active, assumed)) and (answer == Unsat).implies(not(satisfiable(active, assumed))))
  val modelSatisfies = (answer == Sat).implies(satisfied(model, active, assumed))
  val coreIsUnsatSubset = (answer == Unsat).implies((core.subseteq(assumed) and not(satisfiable(active, core))))
  val clearedWithoutAnswer = (answer == Unknown).implies(((model == Set()) and (core == Set())))
  val popRestores = levels.forall((i => (((i >= 1) and (i <= depth)).implies((snapshots.get(i) == below(i))) and (i > depth).implies((stack.get(i) == Set())))))
  val readAgrees = match lastRead {
    | ModelRead(m) => ((answer == Sat) and (m == model))
    | CoreRead(k) => ((answer == Unsat) and (k == core))
    | NoModel => (answer != Sat)
    | NoCore => (answer != Unsat)
    | _ => true
  }
  action step = any {
    {
      nondet clause = clausePool.oneOf()
      addClause(clause)
    },
    pushLevel,
    popLevel,
    {
      nondet assumptions = assumptionPool.oneOf()
      nondet m = (if (satisfiable(active, assumptions)) models(active, assumptions) else Set(Set())).oneOf()
      nondet k = (if (satisfiable(active, assumptions)) Set(Set()) else cores(active, assumptions)).oneOf()
      solve(assumptions, m, k)
    },
    readModel,
    {
      nondet minimal = Set(true, false).oneOf()
      nondet k = (if (((answer == Unsat) and minimal)) subsets(core).filter((c => minimalP(active, c))) else Set(core)).oneOf()
      readCore(minimal, k)
    },
  }
}

module SatSessionTest {
  import SatSession(vars = Set(1, 2, 3), maxDepth = 2, maxClauses = 3, maxWidth = 2, maxAssumptions = 2).*
  run pushPopTest = init.then(addClause(Set(1))).then(pushLevel).then(addClause(Set(-1))).then(popLevel).expect((active == Set(Set(1))))
}
