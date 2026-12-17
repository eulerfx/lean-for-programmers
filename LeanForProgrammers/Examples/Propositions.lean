/-!
# Propositions are not Booleans

Examples from the section *Propositions are not Booleans*.
The IAM versions of these ideas live in `LeanForProgrammers/IAM/Model.lean`.
-/

namespace Propositions

/-! ## Booleans and propositions -/

#eval  (40 + 2 : Nat) == 42   /- true -/
#check (40 + 2 : Nat) = 42    /- 40 + 2 = 42 : Prop -/

/- A false proposition is still a well-formed proposition. -/
#check (40 + 2 : Nat) = 43

/-! ## Reasoning about propositions -/

abbrev AuthorizationCondition (sameTenant hasPermission : Prop) : Prop :=
  sameTenant ∧ hasPermission

theorem authorization_denied_of_tenant_mismatch
    {sameTenant hasPermission : Prop} :
    ¬ sameTenant → ¬ AuthorizationCondition sameTenant hasPermission :=
  fun h hAuth => h hAuth.left

/-! ## Why not just use Bool? -/

#eval decide ((42 : Nat) = 43)  /- false -/

/-! ## Evidence is a value -/

example : (40 + 2 : Nat) = 42 := rfl

/-- Holds by computation: `n + 0` reduces to `n`. -/
example (n : Nat) : n + 0 = n := rfl

/-- Needs a lemma: `0 + n` does not reduce for an unknown `n`. -/
example (n : Nat) : 0 + n = n :=
  Nat.zero_add n

/-! ## Evidence in executable programs -/

theorem existsPositive : ∃ n : Nat, n > 0 :=
  ⟨1, by decide⟩

/-- A subtype: a value packaged with evidence about it. -/
def positive : { n : Nat // n > 0 } :=
  ⟨1, by decide⟩

#eval positive.val  /- 1 -/

abbrev NonEmptyList (α : Type) :=
  { xs : List α // xs ≠ [] }

/-- No `Option`, no exception: the evidence rules out the empty case. -/
def first {α : Type} (xs : NonEmptyList α) : α :=
  match h : xs.val with
  | x :: _ => x
  | []     => False.elim (xs.property h)

#eval first ⟨[3, 1, 2], by decide⟩  /- 3 -/

/-! ## Decisions carry evidence -/

namespace Sketch

/-- How the standard library's `Decidable` is defined: a decision carries
    evidence for whichever answer it gives. -/
class inductive Decidable (p : Prop) where
  | isFalse : (¬ p) → Decidable p
  | isTrue  : p → Decidable p

end Sketch

/-- `if h : …` gives each branch the evidence of its condition. -/
def nonEmpty? {α : Type} [DecidableEq α] (xs : List α) : Option (NonEmptyList α) :=
  if h : xs = [] then
    none
  else
    some ⟨xs, h⟩

#eval (nonEmpty? [1, 2]).map first  /- some 1 -/
#eval (nonEmpty? ([] : List Nat)).map first  /- none -/

/-! ## Proof terms and tactics -/

/-- A proof term: implication is a function type, so proofs compose like functions. -/
theorem composeProofs
    (P Q R : Prop) (pq : P → Q) (qr : Q → R) : P → R :=
  fun hp => qr (pq hp)

/-- The same proof built step by step with tactics. -/
theorem composeProofs'
    (P Q R : Prop) (pq : P → Q) (qr : Q → R) : P → R := by
  intro hp
  have hq := pq hp
  exact qr hq

--set_option diagnostics true
--set_option trace.Meta.synthInstance true

#eval decide ((40 + 2 : Nat) = 42)
#check (∀ n : Nat, n + 0 = n)
#eval decide (∀ n, n < 1000 → n + 0 = n)   -- true
--#eval decide (∀ n : Nat, n + 0 = n)

instance : Decidable (∀ n : Nat, n + 0 = n) := .isTrue (fun _ => Eq.refl _)
#eval decide (∀ n : Nat, n + 0 = n)        -- true

instance : Decidable (∀ n : Nat, 0 + n = n) := .isTrue Nat.zero_add
#eval decide (∀ n : Nat, 0 + n = n)   -- true

example : ∀ n : Nat, n + 0 = n := fun _ => rfl

end Propositions
