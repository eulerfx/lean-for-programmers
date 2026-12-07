import LeanForProgrammers.IAM.RoleResolver

/-!
# Overlapping direct and group assignments

Alice is a staff member. She holds a `dispatcher` assignment scoped directly to
tenant 1 and a `compliance` assignment scoped to group 7, which initially contains
only tenant 2. An administrator adds tenant 1 to group 7.

| | Before | After |
|---|---|---|
| Alice's assignments | dispatcher → tenant 1; compliance → group 7 | unchanged |
| Group 7 | tenant 2 | tenants 1 and 2 |
| Alice's effective roles in tenant 1 | dispatcher | dispatcher, compliance |
| Can Alice dispatch in tenant 1? | yes | **no** |

**P2 — Extending group membership can revoke an existing authorization.**
The edit gives Alice a second distinct effective role in tenant 1, so R2 (staff
role uniqueness) fails and the same dispatch request is denied, even though she
can still reach the tenant and still holds a role permitting dispatch.

The second half of the file models the alternative: validate edits so that a
conflicting policy state is never committed.
-/

namespace IAM.GroupOverlap

def alice : IdentityId := ⟨0⟩
def tenant1 : TenantId := ⟨1⟩
def tenant2 : TenantId := ⟨2⟩
def group7 : ClientGroupId := ⟨7⟩

/-- The permission each action requires in this example. -/
def requiredPermission : Action → Permission
  | .dispatch  => .dispatchLoads
  | .viewLoads => .viewLoads
  | .reviewDQ  => .reviewDQCase

/-- Alice's assignments and group 7's membership before the edit. -/
def initialPolicy : Policy where
  inPopulation i pop := i = alice ∧ pop = .staff
  identityActive _ := True
  identityMemberOfTenant _ _ := False
  hasClientRoleInTenant _ _ _ := False
  staffAssignment i a :=
    i = alice ∧
      ((a.role = .dispatcher ∧ a.scope = .direct tenant1) ∨
       (a.role = .compliance ∧ a.scope = .group group7))
  tenantInGroup t g := t = tenant2 ∧ g = group7
  clientRoleGrants _ _ := False
  staffRoleGrants r perm :=
    (r = .dispatcher ∧ (perm = .dispatchLoads ∨ perm = .viewLoads)) ∨
    (r = .compliance ∧ (perm = .reviewDQCase ∨ perm = .viewLoads))
  permissionAllows perm a := perm = requiredPermission a
  productEnabled _ _ := True
  needsMFA _ := False

/-- The only change: tenant 1 joins group 7. -/
def afterAdditionPolicy : Policy := addTenantToGroup initialPolicy tenant1 group7

/-- Alice acting as staff in tenant 1. -/
def staffSession : Session where
  identityId  := alice
  actingAs    := .staff
  tenant      := tenant1
  verifiedMFA := True
  signedIn    := True

/-- A load owned by tenant 1. -/
def load : Resource := ⟨tenant1, 10⟩

/-- The client-specific resource rule. It has no effect on staff requests. -/
def driverRule : IdentityId → Resource → Action → Prop := fun _ _ _ => False

/-! ## Effective roles before and after -/

/-- Before the edit, dispatcher is Alice's only role in tenant 1. -/
theorem onlyDispatcherBefore {r : StaffRole}
    (h : HasStaffRoleInTenant initialPolicy alice tenant1 r) : r = .dispatcher := by
  obtain ⟨scope, ⟨_, (⟨hr, _⟩ | ⟨_, hs⟩)⟩, covers⟩ := h
  · exact hr
  · subst hs
    exact absurd covers.1 (by decide)

theorem directBefore : HasStaffRoleInTenant initialPolicy alice tenant1 .dispatcher :=
  ⟨.direct tenant1, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, List.mem_singleton_self _⟩

/-- After the edit, the dispatcher assignment still applies directly. -/
theorem directAfter : HasStaffRoleInTenant afterAdditionPolicy alice tenant1 .dispatcher :=
  ⟨.direct tenant1, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, List.mem_singleton_self _⟩

/-- After the edit, the compliance assignment applies through group 7. -/
theorem groupAfter : HasStaffRoleInTenant afterAdditionPolicy alice tenant1 .compliance :=
  ⟨.group group7, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨rfl, rfl⟩⟩

/-! ## P2 -/

theorem canDispatchBefore : CanAct initialPolicy driverRule staffSession load .dispatch where
  signedIn := trivial
  identityActive := trivial
  populationMember := ⟨rfl, rfl⟩
  resourceInSessionTenant := rfl
  canReachTenant := ⟨.dispatcher, directBefore⟩
  uniqueStaffRole := fun _ _ _ h1 h2 =>
    (onlyDispatcherBefore h1).trans (onlyDispatcherBefore h2).symm
  meetsMfaRequirement := fun _ => trivial
  productEnabledForAction := trivial
  effectivePermission :=
    ⟨.dispatchLoads, Or.inl ⟨.dispatcher, directBefore, Or.inl ⟨rfl, Or.inl rfl⟩⟩, rfl⟩
  resourceAllowsAction := trivial

/-- P2: A concrete counterexample to authorization preservation. -/
theorem addingTenantToGroupDeniesExistingDispatch :
    CanAct initialPolicy driverRule staffSession load .dispatch ∧
    CanReachTenant afterAdditionPolicy .staff alice tenant1 ∧
    RoleAllows afterAdditionPolicy .staff alice tenant1 .dispatch ∧
    ¬ CanAct afterAdditionPolicy driverRule staffSession load .dispatch := by
  refine ⟨canDispatchBefore, ⟨.dispatcher, directAfter⟩,
    ⟨.dispatchLoads, ⟨.dispatcher, directAfter, Or.inl ⟨rfl, Or.inl rfl⟩⟩, rfl⟩, ?_⟩
  intro grant
  have impossible := grant.uniqueStaffRole rfl .dispatcher .compliance directAfter groupAfter
  exact StaffRole.noConfusion impossible

/-- The policy after the edit violates the uniqueness invariant. -/
theorem afterAdditionViolatesUniqueness :
    ¬ AtMostOneStaffRolePerIdentityPerTenant afterAdditionPolicy :=
  distinctStaffRolesInTenantViolateUniqueness (by decide) directAfter groupAfter

/-! ## Alternative: reject the edit

Rather than letting a conflicting state exist and denying requests, we can treat
uniqueness as an invariant: validate every candidate configuration and keep the
previous one when the candidate is invalid. Here a configuration is the
executable data a resolver reads. -/

/-- Each list entry is a separately managed assignment, even for identical roles. -/
structure AssignmentConfig where
  assignments : IdentityId → List Assignment
  groups : TenantId → ClientGroupId → Bool

namespace AssignmentConfig

def covering (w : AssignmentConfig) (i : IdentityId) (t : TenantId) : List Assignment :=
  coveringAssignments (w.assignments i) w.groups t

/-- At most one assignment covers any identity–tenant pair. -/
def NonOverlapping (w : AssignmentConfig) : Prop :=
  ∀ i t, (w.covering i t).length ≤ 1

/-- Commit the candidate if it is valid; otherwise keep the previous state. -/
noncomputable def applyEdit {valid : AssignmentConfig → Prop}
    (before : Subtype valid) (candidate : AssignmentConfig) : Subtype valid := by
  classical
  exact if h : valid candidate then ⟨candidate, h⟩ else before

theorem applyEdit_rejected {valid : AssignmentConfig → Prop} {candidate}
    (before : Subtype valid) (bad : ¬ valid candidate) :
    applyEdit before candidate = before := by
  simp [applyEdit, bad]

theorem applyEdit_accepted {valid : AssignmentConfig → Prop} {candidate}
    (before : Subtype valid) (ok : valid candidate) :
    (applyEdit before candidate).val = candidate := by
  simp [applyEdit, ok]

end AssignmentConfig

/-- Alice's configuration before the edit. -/
def initialConfig : AssignmentConfig where
  assignments i := if i = alice then [⟨.dispatcher, .direct tenant1⟩, ⟨.compliance, .group group7⟩] else []
  groups t g := t == tenant2 && g == group7

/-- The candidate configuration with tenant 1 added to group 7. -/
def joinedConfig : AssignmentConfig :=
  { initialConfig with groups := fun t g => initialConfig.groups t g || (t == tenant1 && g == group7) }

/-- Under the non-overlap invariant, the group edit is rejected and every
    previously validated state is preserved. -/
theorem nonOverlapRejectsJoin (before : Subtype AssignmentConfig.NonOverlapping) :
    AssignmentConfig.applyEdit before joinedConfig = before := by
  apply AssignmentConfig.applyEdit_rejected
  intro bound
  exact (by decide : ¬ (joinedConfig.covering alice tenant1).length ≤ 1) (bound alice tenant1)

end IAM.GroupOverlap
