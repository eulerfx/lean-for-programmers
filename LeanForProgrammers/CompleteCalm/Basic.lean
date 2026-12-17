import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic

/-!
# Complete CALM: basic definitions

The foundational propositional model for J. M. Hellerstein,
*Complete CALM: A Unified Criterion for Coordination*
([arXiv:2602.09435](https://arxiv.org/abs/2602.09435)), Sections 2–3 and
Appendices B–C.

An **I/O specification** (`Spec`) relates partially ordered inputs `I`
(where `≤` means accumulation: more information has arrived) to partially
ordered outputs `O` (where `≤` means subsumption: a stronger or more
informative output). A specification is allowed to be nondeterministic —
multiple outputs may be permitted for the same input — and must be total on
`I`. Ordinary functions `f : I → O` embed as a special case (`Spec.ofFun`).

As a distributed run executes, it maintains a specification state (`State`):
the cumulative input received so far and the remainder table `R` of rows
still compatible with all inputs and outputs seen so far. Receiving input
and emitting output (`Event`, `Step`) shrink the remainder table:

* **Consistency** (`Spec.Consistent`): any finite family of independent runs
  can be continued to a single common state at any common upper bound of
  their current inputs.
* **Legality / no commitment** (`Legal`, `CFStep`): an output is legal when
  emitting it never rules out a future input or commits away an incompatible
  alternative.
* **Lifted Monotonicity** (`Spec.LiftedMonotone`) and **row-consistency**
  (`Spec.RowConsistent`): static order-theoretic properties of the
  specification relation `P` that characterize consistency without mentioning
  runs.

Like `IAM/Model.lean`, this file states the semantics as propositions over
arbitrary (possibly infinite) types. Executable specifications, decision
procedures, and compiler refinements build on top of these definitions and
prove agreement with them.

A decision is **incidental** when every possibility it removes is subsumed by some remaining alternative.

A decision is **fateful** when it commits us, thus ruling out a possibility that no remaining alternative subsumes.
A fateful decision is a **commitment**.

-/

namespace CompleteCalm

universe u v


/-! ## Finite transition sequences -/

section Steps

variable {α : Type u} {ε : Type v}

/-- `Steps step a es c` means a finite run from state `a` to state `c` follows
    the exact sequence of event labels `es` under the one-step relation `step`.

    * `α` is the type of states and `ε` is the type of event labels.
    * `step a e b` says a single transition from `a` to `b` labeled `e` is allowed.
    * `Steps` is an indexed inductive proposition: each constructor specifies the
      endpoints and event list it justifies. -/
inductive Steps (step : α → ε → α → Prop) : α → List ε → α → Prop

  /-- The empty run stays at its starting state. -/
  | nil (a : α) : Steps step a [] a

  /-- Prepend one allowed transition to a run starting at its destination. -/
  | cons {a b c : α} {e : ε} {es : List ε} : step a e b → Steps step b es c → Steps step a (e :: es) c

namespace Steps

variable {step step' : α → ε → α → Prop}

/-- Join two runs at their shared intermediate state, concatenating their events. -/
theorem append {a b c : α} {es es' : List ε}
    (h₁ : Steps step a es b) (h₂ : Steps step b es' c) : Steps step a (es ++ es') c := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Lift a single allowed transition to a one-event run. -/
theorem single {a b : α} {e : ε} (h : step a e b) : Steps step a [e] b :=
  .cons h (.nil b)

/-- Split off a run's final event, exposing the preceding run and last transition. -/
theorem snoc_inv {a c : α} {es : List ε} {e : ε} (h : Steps step a (es ++ [e]) c) : ∃ b, Steps step a es b ∧ step b e c := by
  induction es generalizing a with
  | nil =>
    cases h with
    | cons hs hr =>
      cases hr
      exact ⟨a, .nil a, hs⟩
  | cons e' es ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨b, hb, hbe⟩ := ih hr
      exact ⟨b, .cons hs hb, hbe⟩

/-- Monotonicity of the step relation: a run stays valid under any larger one-step transition relation. -/
theorem mono (hmono : ∀ a e b, step a e b → step' a e b)
    {a c : α} {es : List ε} (h : Steps step a es c) :
    Steps step' a es c := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (hmono _ _ _ hs) ih

end Steps

end Steps


/-! ## Specifications (Definitions 1, 5, 16) -/

/-- Definition 16 (I/O specification): partially ordered input and output types together with a
    possibility relation `P ⊆ I × O` that is total on `I`. No finiteness is
    assumed.

    * `≤` on `I` is accumulation: `i <= j` means `j` extends `i` with more input from the environment.
    * `≤` on `O` is subsumption: `o <= u` means `u` extends `o` by subsuming all relevant information in `o`.
    -/
structure Spec (I O : Type*) [PartialOrder I] [PartialOrder O] where

  /-- The possibility relation: `P i o` means output `o` is allowed for input `i`. -/
  P : I → O → Prop

  /-- Totality: every input has at least one permitted output. -/
  total : ∀ i, ∃ o, P i o

namespace Spec

variable {I O : Type*} [PartialOrder I] [PartialOrder O]

/-- Definition 1 (functional specification): every input determines a unique output. -/
def IsFunctional (S : Spec I O) : Prop :=
  ∀ i o₁ o₂, S.P i o₁ → S.P i o₂ → o₁ = o₂

/-- Embed a total function `f : I → O` as a functional specification whose
    possibility relation is the graph of `f`. -/
def ofFun (f : I → O) : Spec I O where
  P i o := f i = o
  total i := ⟨f i, rfl⟩

/-- Definition 5 (fiber): the set `P(i)` of outputs permitted for input `i`. -/
def fiber (S : Spec I O) (i : I) : Set O :=
  {o | S.P i o}

/-- Definition 5 (upper fiber): the set of outputs permitted for all extensions of input `i`. -/
def upperFiber (S: Spec I O) (i : I) : Set O :=
  {o | ∃ j, i ≤ j ∧ S.P j o}


/-- The upper fiber of an input contains the fiber of the input itself. -/
theorem upperFiber_subset_fiber (S : Spec I O) (i : I) : S.fiber i ⊆ S.upperFiber i := by
  intro o ho
  exact ⟨i, le_rfl, ho⟩ --exact Exists.intro i (And.intro le_rfl ho)
  -- unfold upperFiber
  -- change ∃ j, i ≤ j ∧ S.P j o
  -- use i
  -- constructor
  -- · exact le_rfl
  -- · exact ho

/-- The specification induced by a total function is functional. -/
theorem ofFun_IsFunctional (f : I → O) : IsFunctional (ofFun f) := by
  intros _ _ _ h₁ h₂
  exact h₁.symm.trans h₂
  -- intros i o₁ o₂ h₁ h₂
  -- change f i = o₁ at h₁
  -- change f i = o₂ at h₂
  -- calc
  --   o₁ = f i := h₁.symm
  --   f i = o₂ := h₂

/-- Every functional specification has a unique output for each input, i.e., the fiber over any input is a singleton. -/
theorem existsUnique_mem_fiber (S : Spec I O) (h : IsFunctional S) (i : I) : ∃! o : O, o ∈ S.fiber i := by
  obtain ⟨o, ho⟩ := S.total i
  refine ⟨o, ho, ?_⟩
  intro o' ho'
  exact h i o' o ho' ho

/-- Convert a functional specification into a total function by choosing the unique output for each input. -/
noncomputable def toFun (S : Spec I O) (h : IsFunctional S) : I → O :=
  λ i => Classical.choose (existsUnique_mem_fiber S h i)

/-- The output chosen by `toFun` for input `i` belongs to the fiber over `i`. -/
theorem toFun_mem_fiber (S : Spec I O) (h : IsFunctional S) (i : I) : S.toFun h i ∈ S.fiber i :=
  (Classical.choose_spec (S.existsUnique_mem_fiber h i)).1


end Spec


/-! ## Specification states, events, and transitions (Definitions 3, 4, 9, 11, 49) -/

/-- Definition 3 (specification state): the cumulative input received so far and
    the remainder table `R` of rows still compatible with the run.

    State validity (Definition 3's conditions, plus `R ⊆ P`) is kept as a
    separate predicate `Spec.Valid`; every reachable state satisfies it. -/
@[ext]
structure State (I O : Type*) where

  /-- Cumulative input received so far. -/
  cur : I

  /-- Rows still compatible with the inputs and outputs observed so far. -/
  R : Set (I × O)


namespace State

variable {I O : Type*} [PartialOrder O]

/-- The upper fiber of a state contains all outputs that can be obtained from inputs extending the current input. -/
def upperFiber (s: State I O) : Set O :=
  {o | ∃ i, (i, o) ∈ s.R}

/-- Definition 6: a state is determined if its upper fiber contains exactly one output. -/
def determined (s: State I O) : Prop :=
  ∃! o, o ∈ upperFiber s

/-- Definition 7: an output is legal at a state every output in the upper fiber extends it. -/
def legal (s: State I O) (o: O) : Prop :=
  (s.cur, o) ∈ s.R ∧ ∀ o' ∈ upperFiber s, o ≤ o'


end State


/-- Definition 11 (specification events). An input event records the new
    cumulative input; an output event records an emitted output. -/
inductive Event (I O : Type*)

  /-- Record the new cumulative input `j`. -/
  | input (j : I)

  /-- Record an emitted output `o`. -/
  | output (o : O)

  deriving DecidableEq, Repr

/-- Extract the outputs emitted by an event sequence, in order. -/
def emitted {I O : Type*} : List (Event I O) → List O
  | [] => []
  | .input _ :: es => emitted es
  | .output o :: es => o :: emitted es

section Transitions

variable {I O : Type*} [PartialOrder I] [PartialOrder O]

/-- Equation 3 and Equation 5: input and output transitions on specification states.

    * `input j` is enabled at `(cur, R)` when `j` is legal (Definition 4: `R`
      still has a row at `j`) and `cur ≤ j`; it retains the rows with `j ≤ r.1`
      (input loss).
    * `output o` is enabled when `o` is a current output (`(cur, o) ∈ R`); it
      retains the rows with `o ≤ r.2` (Definitions 9 / 49: commitment and
      output subsumption happen atomically). -/
inductive Step : State I O → Event I O → State I O → Prop

  /-- Advance to a legal input extension and drop rows that do not extend it. -/
  | input {s : State I O} {j : I} (hlegal : ∃ o, (j, o) ∈ s.R) (hle : s.cur ≤ j) :
      Step s (.input j) ⟨j, {r | r ∈ s.R ∧ j ≤ r.1}⟩

  /-- Emit a current output and drop rows whose outputs do not extend it. -/
  | output {s : State I O} {o : O} (hcur : (s.cur, o) ∈ s.R) :
      Step s (.output o) ⟨s.cur, {r | r ∈ s.R ∧ o ≤ r.2}⟩

/-- Legality of an output in lifted form (Section 3.2 / Proposition 16):
    `o` is legal at state `s` when every remaining row `(k, x) ∈ s.R` can be
    reconciled at the same input `k` with some `(k, u) ∈ s.R` whose output `u`
    extends both `o` and `x`. Emitting a legal output never applies a
    commitment. -/
def Legal (s : State I O) (o : O) : Prop :=
  ∀ r ∈ s.R, ∃ u : O, (r.1, u) ∈ s.R ∧ o ≤ u ∧ r.2 ≤ u

/-- A commitment-free step: an allowed transition whose output, if any, is legal. -/
def CFStep (s : State I O) (e : Event I O) (t : State I O) : Prop :=
  Step s e t ∧ ∀ o, e = .output o → Legal s o

end Transitions


/-! ## Order-theoretic lifts (Section 3.1, Definition 19) -/

section OrderLifts

variable {O : Type*} [PartialOrder O]

/-- The joint refinement lift `A ⊴ B` (Section 3.1): every nonempty finite
    subset of `A` has a common upper bound in `B`. -/
def JointRefines (A B : Set O) : Prop :=
  ∀ X : Finset O, X.Nonempty → (↑X : Set O) ⊆ A → ∃ u ∈ B, ∀ x ∈ X, x ≤ u

/-- Definition 19 (directed set): every nonempty finite subset has a common
    upper bound within the set itself, i.e., `F ⊴ F`. -/
abbrev DirectedSet (F : Set O) : Prop :=
  JointRefines F F

end OrderLifts


/-! ## Canonical runs, consistency, and Lifted Monotonicity -/

namespace Spec

variable {I O : Type*} [PartialOrder I] [PartialOrder O] (S : Spec I O)

/-- The selection `P[in ≥ i, out ≥ o₁, …, out ≥ oₘ]` from Lemma 1: rows of `P`
    whose input extends `i` and whose output extends every output in `E`. -/
def sel (i : I) (E : List O) : Set (I × O) :=
  {r | S.P r.1 r.2 ∧ i ≤ r.1 ∧ ∀ o ∈ E, o ≤ r.2}

/-- Equation 2: the canonical state `σ_P(i) = (i, P[in ≥ i])`. -/
def canon (i : I) : State I O :=
  ⟨i, {r | S.P r.1 r.2 ∧ i ≤ r.1}⟩

/-- Definition 3 (valid specification state), together with remainder `R ⊆ P`. -/
structure Valid (s : State I O) : Prop where

  /-- Every remaining row belongs to the specification `P`. (R ⊆ P) -/
  subset_P : ∀ r ∈ s.R, S.P r.1 r.2

  /-- There is at least one remaining row at the current input. (Definition 3 (1)) -/
  has_cur : ∃ o, (s.cur, o) ∈ s.R

  /-- Every remaining row has input extending the current input. (Definition 3 (2)) -/
  ge_cur : ∀ r ∈ s.R, s.cur ≤ r.1


/-- Definition 8: a commitment is an event that strictly reduces the remainder `R`
    while preserving the current input and ensuring no new upper bounds are introduced
    for the removed rows. -/
def IsCommitment (e: State I O → Option (State I O)) : Prop :=
  ∀ s t, S.Valid s →  e s = some t →
    t.R ⊂ s.R ∧
    (∀ k u w, (k, u) ∈ s.R \ t.R → (k, w) ∈ t.R → ¬ u ≤ w) ∧
    t.cur = s.cur

/-- Definition 13 (canonical run): a finite event sequence starting from a
    canonical state `σ_P(start)` and ending at `last`.
    Runs are consistent when they are confluent as input grows
    (at any input extending all of the runs, they still reach a common state).
    Confluence is an operational property of all the runs a spec allows. -/
structure Run where

  /-- Input of the canonical state where the run begins. -/
  start : I

  /-- Event labels in execution order. -/
  events : List (Event I O)

  /-- State reached after all events (or `canon start` when `events = []`). -/
  last : State I O

  /-- Evidence that `events` takes `canon start` to `last`. -/
  steps : Steps Step (S.canon start) events last


/-- A state reachable from some canonical state via a finite sequence of steps. -/
def Reachable (s : State I O) : Prop :=
  ∃ i es, Steps Step (S.canon i) es s

/-- A state reachable from some canonical state without applying any commitment. -/
def ReachableCF (s : State I O) : Prop :=
  ∃ i es, Steps CFStep (S.canon i) es s

/-- A run is commitment-free when none of its output events applies a commitment. -/
def Run.CommitmentFree {S : Spec I O} (ρ : S.Run) : Prop :=
  Steps CFStep (S.canon ρ.start) ρ.events ρ.last

/-- State `t` can be reached from state `s` by continuing with zero or more events. -/
def Continues (s t : State I O) : Prop :=
  ∃ es, Steps Step s es t

/-- Definition 14 (confluence at an input): a finite family of runs (indexed by
    `Fin n`) can each be continued to one common valid specification state whose
    current input is `j`. -/
def ConfluentAt {n : Nat} (runs : Fin n → S.Run) (j : I) : Prop :=
  ∃ t : State I O, S.Valid t ∧ t.cur = j ∧ ∀ r, Continues (runs r).last t

/-- Definition 15 (consistency): every finite family of runs is confluent at
    every common input extension of their current inputs. -/
def Consistent : Prop :=
  ∀ (n : Nat) (runs : Fin n → S.Run) (j : I),
    (∀ r, (runs r).last.cur ≤ j) → S.ConfluentAt runs j

/-- Consistency restricted to pairs of runs (`n = 2`). -/
def PairwiseConsistent : Prop :=
  ∀ (runs : Fin 2 → S.Run) (j : I),
    (∀ r, (runs r).last.cur ≤ j) → S.ConfluentAt runs j

/-- "No output event of any run applies a commitment" (Lemma 2). -/
def AllRunsCommitmentFree : Prop :=
  ∀ ρ : S.Run, ρ.CommitmentFree

/-- Every current output at every reachable state is legal. -/
def LegalEverywhere : Prop :=
  ∀ s, S.Reachable s → ∀ o, (s.cur, o) ∈ s.R → Legal s o

/-- Every current output at every commitment-free reachable state is legal
    (Propositions 2 and 4). -/
def LegalEverywhereCF : Prop :=
  ∀ s, S.ReachableCF s → ∀ o, (s.cur, o) ∈ s.R → Legal s o

/-- Every permitted output is legal at its canonical state. -/
def LegalAtCanon : Prop :=
  ∀ i o, S.P i o → Legal (S.canon i) o


/-! ### Lifted Monotonicity and row-consistency (Definitions 18–21)
    Lifted monotonicity is a static property of the spec's table:
    it can be checkled on pairs of rows, without exploring runs.
    Functional CALM and Complete CALM show that lifted monotonicity and confluence coincide:
    the runs a spec allows are consistent exactly when the spec is lifted monotone. -/

/-- Definition 2 (Functional Monotonicity): a functional spec is monotone if its outputs respect the input order. -/
def FunMonotone : Prop := IsFunctional S ∧ ∀ i j o1 o2, i ≤ j → S.P i o1 → S.P j o2 → o1 ≤ o2

/-- Definition 2 (Functional Monotonicity): a functional spec is monotone if its outputs respect the input order. -/
def FunMonotone' (h : IsFunctional S) : Prop := ∀ i j, i ≤ j → toFun S h i ≤ toFun S h j

def FunMonotone'' (_h : IsFunctional S) : Prop :=
  ∀ ⦃i j o u⦄, i ≤ j → S.P i o → S.P j u → o ≤ u

/-- Definition 18 (Relational Monotonicity): whenever `i ≤ j`, every output
    allowed at `i` is extended by some output allowed at `j`. -/
def RelMonotone : Prop :=
  ∀ i j o, i ≤ j → S.P i o → ∃ u, S.P j u ∧ o ≤ u

/-- Definition 19 (directed fibers): every fiber `P(i)` is a directed set. -/
def DirectedFibers : Prop :=
  ∀ i, DirectedSet (S.fiber i)

/-- Definition 20 (Lifted Monotonicity): `i ≤ j → P(i) ⊴ P(j)`. -/
def LiftedMonotone : Prop :=
  ∀ i j, i ≤ j → JointRefines (S.fiber i) (S.fiber j)

/-- Definition 21 (row-consistency): every finite set of rows of `P` has a
    common output extension at every common input extension of their inputs. -/
def RowConsistent : Prop :=
  ∀ (F : Finset (I × O)), (∀ r ∈ F, S.P r.1 r.2) →
    ∀ j, (∀ r ∈ F, r.1 ≤ j) → ∃ u, S.P j u ∧ ∀ r ∈ F, r.2 ≤ u

/-- Row-consistency restricted to pairs of rows (Appendix C.1, "pairs suffice"). -/
def PairwiseRowConsistent : Prop :=
  ∀ i₁ o₁ i₂ o₂ j, S.P i₁ o₁ → S.P i₂ o₂ → i₁ ≤ j → i₂ ≤ j →
    ∃ u, S.P j u ∧ o₁ ≤ u ∧ o₂ ≤ u

/-- Definition 2 (Functional Monotonicity): relational monotonicity of a function corresponds to the usual monotonicity. -/
theorem ofFun_relMonotone_iff (f : I → O) : (ofFun f).RelMonotone ↔ Monotone f := by
  constructor
  · intro h i j hij
    obtain ⟨u, hu, hle⟩ := h i j (f i) hij rfl
    change f j = u at hu
    exact hu ▸ hle
  · intro hf i j o hij ho
    change f i = o at ho
    exact ⟨f j, rfl, ho ▸ hf hij⟩

end Spec

end CompleteCalm
