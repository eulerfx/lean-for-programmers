/-- A SAT instance for the placement problem, consisting of nodes, zones, shards,
    replication factor, node capacities, and per-replica load. -/
structure Inst where

  /-- Number of nodes. -/
  N : Nat

  /-- Number of zones. -/
  Z : Nat

  /-- Number of shards. -/
  S : Nat

  /-- Replication factor. -/
  rf : Nat

  /-- Zone assignment for each node. -/
  zone : Fin N → Fin Z

  /-- Capacity of each node. -/
  cap  : Fin N → Nat

  /-- Load of each shard replica. -/
  load : Fin S → Nat

/-- A placement of shards onto nodes for a given instance `I`. -/
abbrev Placement (I : Inst) := Fin I.S → Fin I.N → Bool

/-- Count the number of replicas of shard `s` according to placement `p`. -/
def replicas (I : Inst) (p : Placement I) (s : Fin I.S) : Nat :=
  (List.finRange I.N).countP (p s ·)

/-- Count the number of replicas of shard `s` in zone `z` according to placement `p`. -/
def inZone (I : Inst) (p : Placement I) (s : Fin I.S) (z : Fin I.Z) : Nat :=
  (List.finRange I.N).countP (fun n => p s n && I.zone n == z)

/-- Compute the total load on node `n` according to placement `p`. -/
def nodeLoad (I : Inst) (p : Placement I) (n : Fin I.N) : Nat :=
  ((List.finRange I.S).map fun s => if p s n then I.load s else 0).sum

/-- Every shard has rf replicas, losing any one zone leaves a majority,
    and no node is over capacity. -/
def Valid (I : Inst) (p : Placement I) : Prop :=
  (∀ s, replicas I p s = I.rf) ∧
  (∀ s z, 2 * inZone I p s z < I.rf) ∧
  (∀ n, nodeLoad I p n ≤ I.cap n)

instance (I : Inst) (p : Placement I) : Decidable (Valid I p) := by
  unfold Valid; infer_instance

/-- `zones[i]` is node i's zone, `caps[i]` its capacity, `loads[j]` shard j's load.
 * `rf`     - replication factor
 * `Z`      - number of zones
 * `S`      - number of shards
 * `zones`  - node i's zone
 * `caps`   - node i's capacity
 * `loads`  - shard j's load
 -/
def Inst.ofLists (rf Z : Nat) (hZ : 0 < Z) (zones caps loads : List Nat) : Inst where
  N := zones.length
  Z := Z
  S := loads.length
  rf := rf
  zone n := ⟨zones.getD n.val 0 % Z, Nat.mod_lt _ hZ⟩
  cap n := caps.getD n.val 0
  load s := loads.getD s.val 0


/-- All k-element sublists, in lexicographic order.
 * `k` - size of the sublists
 * `List α` - the input list
 * `α` - the type of elements in the list
 -/
def subsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs


def zoneOk (I : Inst) (ns : List (Fin I.N)) : Bool :=
  (List.finRange I.Z).all fun z => 2 * ns.countP (fun n => I.zone n == z) < I.rf


/-- Backtracking, shard by shard: try each rf-subset of nodes that respects the zone
    rule and the remaining capacity. Returns node indices per shard. -/
def solve (I : Inst) : Option (List (List Nat)) :=
  go (List.finRange I.S) I.cap
  where
    go : List (Fin I.S) → (Fin I.N → Nat) → Option (List (List Nat))
      | [], _ => some []
      | s :: rest, rem =>
        (subsets I.rf (List.finRange I.N)).findSome? fun ns =>
          if zoneOk I ns && ns.all (fun n => I.load s ≤ rem n) then
            let rem' := fun n => if ns.contains n then rem n - I.load s else rem n
            (go rest rem').map (ns.map (·.val) :: ·)
          else none

/-- Convert a solution (list of node indices per shard) into a placement function. -/
def toPlacement (I : Inst) (sol : List (List Nat)) : Placement I :=
  fun s n => (sol.getD s.val []).contains n.val




/-- Feasible, and tight: rf = 3 over 3 zones forces exactly one replica per zone,
    and each zone's capacity (10) equals the total load (10). -/
def I₁ : Inst := Inst.ofLists
  (rf := 3)
  (Z := 3)
  (hZ := by decide)
  (zones := [0, 0, 1, 1, 2, 2])
  (caps  := [5, 5, 5, 5, 5, 5])
  (loads := [3, 3, 2, 2])


/-- Infeasible, though every aggregate check passes:
    total capacity 122 ≥ rf · Σload = 30; 3 zones suffice for rf = 3;
    zone 2's capacity (10) equals Σload (10).
    Zone 2 must hold one replica of every shard, and {3,3,3,1}
    does not pack into two bins of 5. -/
def I₂ : Inst := Inst.ofLists
  (rf := 3)
  (Z := 3)
  (hZ := by decide)
  (zones := [0, 1, 1, 2, 2])
  (caps  := [100, 6, 6, 5, 5])
  (loads := [3, 3, 3, 1])



#eval solve I₁   -- some [[0, 2, 4], [1, 3, 5], [0, 2, 4], [1, 3, 5]]
#eval solve I₂   -- none


theorem I₁_feasible : ∃ p, Valid I₁ p :=
  ⟨toPlacement I₁ [[0, 2, 4], [1, 3, 5], [0, 2, 4], [1, 3, 5]], by decide⟩


/-! ## Infeasible: `solve I₂ = none` is evidence, not proof

  Two routes to a theorem:
  (a) Prove the search complete, then compute.  Fine for small spaces.
  (b) Hand the instance to an SMT solver and check its certificate.
      The route that survives scale.
-/

--theorem solve_complete (I : Inst) : solve I = none → ¬ ∃ p, Valid I p := by
--  sorry  -- the real exercise for route (a)


/-! ## Route (b): emit SMT-LIB (QF_LIA) -/

def toSMTLib (I : Inst) : String := Id.run do
  let ns := List.finRange I.N
  let ss := List.finRange I.S
  let x (s : Fin I.S) (n : Fin I.N) : String := s!"x_{s.val}_{n.val}"
  let ind (s : Fin I.S) (n : Fin I.N) (w : Nat) : String := s!"(ite {x s n} {w} 0)"
  let sum (ts : List String) : String := "(+ 0 " ++ " ".intercalate ts ++ ")"
  let mut out := "(set-logic QF_LIA)\n"
  for s in ss do
    for n in ns do
      out := out ++ s!"(declare-const {x s n} Bool)\n"
  for s in ss do
    out := out ++ s!"(assert (= {sum (ns.map fun n => ind s n 1)} {I.rf}))\n"
    for z in List.finRange I.Z do
      let inZ := ns.filter fun n => I.zone n == z
      out := out ++ s!"(assert (< (* 2 {sum (inZ.map fun n => ind s n 1)}) {I.rf}))\n"
  for n in ns do
    out := out ++ s!"(assert (<= {sum (ss.map fun s => ind s n (I.load s))} {I.cap n}))\n"
  out := out ++ "(check-sat)\n"
  return out

--#eval IO.FS.writeFile "placement_I2.smt2" (toSMTLib I₂)
-- $ z3 placement_I2.smt2    →  unsat


/-- Pipe an SMT-LIB script to a solver and return what it prints. -/
def runSolver (script : String) (cmd := "z3") (args := #["-in"]) : IO String := do
  let child ← IO.Process.spawn
    { cmd, args, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr (script ++ "(exit)\n")   -- (exit) makes z3 quit without waiting for EOF
  stdin.flush
  let out ← child.stdout.readToEnd
  discard child.wait
  return out.trimAscii.toString
