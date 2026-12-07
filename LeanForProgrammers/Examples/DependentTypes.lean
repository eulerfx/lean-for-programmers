import Mathlib.Tactic.DeriveFintype
import LeanForProgrammers.IAM.Model

/-!
# Types that depend on values

Examples from the section *Types that depend on values*.

These are self-contained teaching versions of the IAM vocabulary (in the
`DependentTypes` namespace), so that `deriving Fintype` can be shown directly.
This file is the only one in the project that needs Mathlib.

Note: with this Mathlib release, the `Fintype` deriving handler needs
`backward.isDefEq.respectTransparency` turned off (Mathlib's own tests do the same).
-/

namespace DependentTypes

/-! ## Everything is a term, and every term has a type -/

#check 42          /- 42 : Nat -/
#check Nat         /- Nat : Type -/
#check Type        /- Type : Type 1 -/
#check Prop        /- Prop : Type -/
#check List Nat    /- List Nat : Type -/

/-- A type defined by function application. -/
def Numbers : Type := List Nat
def xs : Numbers := [1, 2]

/-- A parameter ranging over type constructors (higher-kinded polymorphism). -/
def applyTwice (F : Type → Type) (α : Type) : Type := F (F α)

example : applyTwice List Nat = List (List Nat) := rfl

/-! ## A function that returns a type -/

inductive Population where
  | client | staff
  deriving DecidableEq

set_option backward.isDefEq.respectTransparency false in
inductive ClientRole where
  | admin | driver | owner | dispatcher
  | safety | accountant | eld
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
inductive StaffRole where
  | support | accountManager | dispatcher
  | compliance | superAdmin
  deriving DecidableEq, Fintype, Repr

/-- The role type for each acting capacity. -/
abbrev RoleType : Population → Type
  | .client => ClientRole
  | .staff  => StaffRole

/-- The result type depends on the *value* `p`. -/
def rolesFor : (p : Population) → List (RoleType p)
  | .client => ClientRole.enumList
  | .staff  => StaffRole.enumList

def staffRoles : List StaffRole := rolesFor .staff

#eval staffRoles
/- [support, accountManager, dispatcher, compliance, superAdmin] -/

/-- A role taken from `rolesFor p` can be passed on as a `RoleType p`
    without branching on `p` again. -/
def firstRole? (p : Population) : Option (RoleType p) := (rolesFor p).head?

/-! ## Indexing by a role -/

/-- Assignments accompanied by evidence that their role is `r`. -/
abbrev AssignmentOf (r : IAM.StaffRole) : Type :=
  { a : IAM.Assignment // a.role = r }

def dispatchTenant1 : AssignmentOf .dispatcher :=
  ⟨⟨.dispatcher, .direct ⟨1⟩⟩, rfl⟩

/-! ## A numerical index -/

/-- A vector of exactly `n` zeros. `n` is an ordinary value, possibly read at runtime. -/
def zeroVector (n : Nat) : Vector Nat n :=
  Vector.replicate n 0

#eval zeroVector 3
/- #v[0, 0, 0] -/

example : (zeroVector 3).size = 3 := rfl

end DependentTypes
