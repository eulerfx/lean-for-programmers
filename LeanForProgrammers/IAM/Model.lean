/-!
# A model of multi-tenant authorization

The propositional model of the IAM case study from
*Lean for programmers I — Saying more with types*.

One deployment serves many organizations (tenants). An identity can act as a
**client** of a tenant or as **staff** of the software provider. Staff hold role
assignments scoped to all tenants, an explicit list of tenants, or a named group
of tenants.

The central definition is `CanAct`, which states exactly when a session may
perform an action on a resource. Its fields correspond to the requirements
discussed in the article:

* **R1 — Tenant isolation.** A resource must belong to the session's tenant.
* **R2 — Staff role uniqueness.** A staff member may act in a tenant only if they
  hold at most one distinct effective staff role there.
* **R3 — Effective permission.** A permission obtained through a role or an
  applicable individual grant must allow the requested action.
* **R4 — Authentication.** The session must be signed in and have verified MFA
  when required.
* **R5 — Product enablement.** The tenant must have the relevant product enabled.
-/

namespace IAM

/-! ## Identifiers -/

/-- Stable identifier for a human identity across tenants. -/
structure IdentityId where
  value : Nat
  deriving DecidableEq, Repr

/-- Identifier of a tenant (an organization served by the deployment). -/
structure TenantId where
  value : Nat
  deriving DecidableEq, Repr

/-- Identifier of a named group of tenants. -/
structure ClientGroupId where
  value : Nat
  deriving DecidableEq, Repr

/-! ## Domain vocabulary -/

/-- A capacity in which an identity may act. An identity may belong to both
    populations or neither. -/
inductive Population where

  /-- A user acting on behalf of a tenant. -/
  | client

  /-- A member of the software provider's staff. -/
  | staff

  deriving DecidableEq, Repr

/-- The products a tenant may have enabled. -/
inductive Product where

  /-- Transportation management: loads and dispatch. -/
  | tms

  /-- Fleet compliance covers driver qualification and monitoring. -/
  | fleetCompliance

  deriving DecidableEq, Repr

/-- The actions that can be requested. -/
inductive Action where
  | viewLoads
  | dispatch
  | reviewDQ
  deriving DecidableEq, Repr

/-- Representative fine-grained permissions from a shared catalog. -/
inductive Permission where
  | viewLoads
  | dispatchLoads
  | completeLoad
  | reviewDQCase
  deriving DecidableEq, Repr

/-- Roles a client user can hold within a tenant. -/
inductive ClientRole where
  | admin | driver | owner | dispatcher
  | safety | accountant | eld
  deriving DecidableEq, Repr

/-- Roles a staff member can hold. -/
inductive StaffRole where
  | support | accountManager | dispatcher
  | compliance | superAdmin
  deriving DecidableEq, Repr

/-- The product an action belongs to. -/
def productFor : Action → Product
  | .viewLoads | .dispatch => .tms
  | .reviewDQ => .fleetCompliance

/-! ## Scopes and assignments -/

/-- The set of tenants a staff assignment applies to. -/
inductive Scope where
  /-- Every tenant. -/
  | all
  /-- An explicit list of tenants. -/
  | clients (tenants : List TenantId)
  /-- The tenants currently in a group. -/
  | group (id : ClientGroupId)

/-- A single directly assigned tenant is a singleton client list. -/
abbrev Scope.direct (tenant : TenantId) : Scope := .clients [tenant]

/-- A staff assignment grants one role across its entire scope. -/
structure Assignment where
  role : StaffRole
  scope : Scope

/-- An assignment paired with evidence that its role is the requested value. -/
abbrev AssignmentOf (r : StaffRole) : Type := { a : Assignment // a.role = r }

/-- The successful comparison supplies the proof carried by each result. -/
def assignmentsForRole (r : StaffRole) (xs : List Assignment) : List (AssignmentOf r) :=
  xs.filterMap fun a => if h : a.role = r then some ⟨a, h⟩ else none

/-- Projecting the results to ordinary assignments gives exactly the input members with role `r`. -/
theorem mem_assignmentsForRole_iff (r : StaffRole) (xs : List Assignment) (a : Assignment) :
    a ∈ (assignmentsForRole r xs).map Subtype.val ↔ a ∈ xs ∧ a.role = r := by
  simp [assignmentsForRole]

/-- Computational scope coverage, given a Boolean group-membership check. -/
def Scope.includesTenant (inGroup : TenantId → ClientGroupId → Bool) (t : TenantId) : Scope → Bool
  | .all             => true
  | .clients tenants => tenants.contains t
  | .group g         => inGroup t g

/-- The assignments whose scope covers tenant `t`. -/
def coveringAssignments
    (assignments : List Assignment)
    (inGroup : TenantId → ClientGroupId → Bool)
    (t : TenantId) : List Assignment :=
  assignments.filter (fun assignment => assignment.scope.includesTenant inGroup t)

/-! ## Policy -/

/-- The facts an authorization decision depends on, stated as relations. -/
structure Policy where

  /-- An identity belongs to a population. -/
  inPopulation : IdentityId → Population → Prop

  /-- An identity is active. -/
  identityActive : IdentityId → Prop

  /-- An identity is a member of a tenant (client access). -/
  identityMemberOfTenant : IdentityId → TenantId → Prop

  /-- An identity holds a client role within a tenant. -/
  hasClientRoleInTenant : IdentityId → TenantId → ClientRole → Prop

  /-- An identity holds a staff assignment. -/
  staffAssignment : IdentityId → Assignment → Prop

  /-- A tenant belongs to a group. -/
  tenantInGroup : TenantId → ClientGroupId → Prop

  /-- A client role grants a permission. -/
  clientRoleGrants : ClientRole → Permission → Prop

  /-- A staff role grants a permission. -/
  staffRoleGrants : StaffRole → Permission → Prop

  /-- Individual grants, scoped to a population, identity and tenant. -/
  individualGrant : Population → IdentityId → TenantId → Permission → Prop := fun _ _ _ _ => False

  /-- A permission authorizes an action. -/
  permissionAllows : Permission → Action → Prop := fun _ _ => False

  /-- A product is enabled for a tenant. -/
  productEnabled : TenantId → Product → Prop

  /-- A tenant requires MFA for its client users. -/
  needsMFA : TenantId → Prop

/-- Relational view of a recorded assignment. -/
def Policy.assignedStaffRoleInScope (p : Policy) (i : IdentityId) (r : StaffRole) (s : Scope) : Prop :=
  p.staffAssignment i ⟨r, s⟩

/-- Propositional scope coverage: what it *means* for a scope to cover a tenant. -/
def Scope.covers (p : Policy) (t : TenantId) : Scope → Prop
  | .all             => True
  | .clients tenants => t ∈ tenants
  | .group g         => p.tenantInGroup t g

/-- Deciding coverage only requires a decision procedure for group membership. -/
instance (p : Policy) (t : TenantId) [DecidablePred (p.tenantInGroup t)] (s : Scope) : Decidable (s.covers p t) := by
  cases s <;> unfold Scope.covers <;> infer_instance

/-- There is a scope `s` in which identity `i` is assigned role `r`,
    and that scope covers tenant `t` under policy `p`. -/
def HasStaffRoleInTenant (p : Policy) (i : IdentityId) (t : TenantId) (r : StaffRole) : Prop :=
  ∃ s : Scope, p.assignedStaffRoleInScope i r s ∧ s.covers p t

/-- R2: any two staff roles identity `i` holds in tenant `t` are equal. -/
def AtMostOneStaffRoleInTenant (p : Policy) (i : IdentityId) (t : TenantId) : Prop :=
  ∀ (r1 : StaffRole) (r2 : StaffRole), HasStaffRoleInTenant p i t r1 → HasStaffRoleInTenant p i t r2 → r1 = r2

/-- R2 as a policy *invariant*: it holds for every identity and tenant. -/
def AtMostOneStaffRolePerIdentityPerTenant (p : Policy) : Prop :=
  ∀ (i : IdentityId) (t : TenantId), AtMostOneStaffRoleInTenant p i t

/-- An identity acting as `actingAs` can reach tenant `t`. -/
def CanReachTenant (p : Policy) (actingAs : Population) (i : IdentityId) (t : TenantId) : Prop :=
  match actingAs with
  | .client => p.identityMemberOfTenant i t
  | .staff  => ∃ r, HasStaffRoleInTenant p i t r

/-! ## Permissions -/

/-- Permissions inherited through a role in the selected tenant and capacity. -/
def RolePermission (p : Policy) (cap : Population) (i : IdentityId) (t : TenantId) (perm : Permission) : Prop :=
  match cap with
  | .client => ∃ r, p.hasClientRoleInTenant i t r ∧ p.clientRoleGrants r perm
  | .staff  => ∃ r, HasStaffRoleInTenant p i t r ∧ p.staffRoleGrants r perm

/-- Individual grants supplement a role held in the same tenant and capacity. -/
def IndividualPermission (p : Policy) (cap : Population) (i : IdentityId) (t : TenantId) (perm : Permission) : Prop :=
  (match cap with
   | .client => ∃ r, p.hasClientRoleInTenant i t r
   | .staff  => ∃ r, HasStaffRoleInTenant p i t r) ∧ p.individualGrant cap i t perm

/-- A permission held through a role or an individual grant. -/
def EffectivePermission (p : Policy) (cap : Population) (i : IdentityId) (t : TenantId) (perm : Permission) : Prop :=
  RolePermission p cap i t perm ∨ IndividualPermission p cap i t perm

/-- Some role-derived permission allows the action. -/
def RoleAllows (p : Policy) (cap : Population) (i : IdentityId) (t : TenantId) (a : Action) : Prop :=
  ∃ perm, RolePermission p cap i t perm ∧ p.permissionAllows perm a

/-- Some effective permission allows the action. -/
def PermissionAllowsAction (p : Policy) (cap : Population) (i : IdentityId) (t : TenantId) (a : Action) : Prop :=
  ∃ perm, EffectivePermission p cap i t perm ∧ p.permissionAllows perm a

/-- No individual grant implies effective permission is equivalent to role permission.
    That is, if there is no individual grant for the given identity, tenant, and permission,
    then the effective permission depends solely on the role-derived permission. -/
theorem effectivePermission_iff_rolePermission_of_no_individualGrant
    {p : Policy} {cap i t perm}
    (none : ¬ p.individualGrant cap i t perm) :
    EffectivePermission p cap i t perm ↔ RolePermission p cap i t perm :=
  ⟨fun h => h.elim id (fun individual => (none individual.2).elim), Or.inl⟩

/-! ## Sessions, resources and `CanAct` -/

/-- An identity acting in some capacity within a tenant, with its sign-in and
    MFA status. `verifiedMFA` and `signedIn` are propositions, not runtime flags:
    an authorization decision may require evidence for them. -/
structure Session where
  identityId  : IdentityId
  actingAs    : Population
  tenant      : TenantId
  verifiedMFA : Prop
  signedIn    : Prop

/-- A resource belongs to a tenant and has an id. -/
structure Resource where
  tenant : TenantId
  id     : Nat

/-- Client users are further constrained by a business rule; staff are not. -/
def ResourceAllowsAction
  (actingAs : Population)
  (clientRule : IdentityId → Resource → Action → Prop)
  (i : IdentityId)
  (x : Resource)
  (a : Action) : Prop :=
  match actingAs with
  | .staff  => True
  | .client => clientRule i x a

/-- Session `s` may perform action `a` on resource `x` under policy `p`.
    Each field is a piece of evidence the decision requires. -/
structure CanAct (p : Policy) (clientRule : IdentityId → Resource → Action → Prop) (s : Session) (x : Resource) (a : Action) : Prop where

  /-- R4: Authentication (sign-in). -/
  signedIn : s.signedIn

  /-- The identity is active. -/
  identityActive : p.identityActive s.identityId

  /-- The identity belongs to the population it is acting as. -/
  populationMember : p.inPopulation s.identityId s.actingAs

  /-- R1: Tenant isolation. -/
  resourceInSessionTenant : x.tenant = s.tenant

  /-- The session can reach its tenant in its acting capacity. -/
  canReachTenant : CanReachTenant p s.actingAs s.identityId s.tenant

  /-- R2: Staff role uniqueness. -/
  uniqueStaffRole : s.actingAs = .staff → AtMostOneStaffRoleInTenant p s.identityId s.tenant

  /-- R4: Authentication (MFA): always for staff, and for clients when the tenant requires it. -/
  meetsMfaRequirement : (p.inPopulation s.identityId .staff ∨ p.needsMFA s.tenant) → s.verifiedMFA

  /-- R5: Product enablement. -/
  productEnabledForAction : p.productEnabled s.tenant (productFor a)

  /-- R3: Effective permission. -/
  effectivePermission : PermissionAllowsAction p s.actingAs s.identityId s.tenant a

  /-- Client-specific resource rule. -/
  resourceAllowsAction : ResourceAllowsAction s.actingAs clientRule s.identityId x a

/-! ## Consequences of the rules -/

section Consequences

variable {p : Policy} {s : Session} {x : Resource} {a : Action} {clientRule : IdentityId → Resource → Action → Prop}

/-- P1: A request targeting another tenant cannot be authorized. -/
theorem resourceTenantMismatchDeniesAction (h : x.tenant ≠ s.tenant) : ¬ CanAct p clientRule s x a :=
  fun grant => h grant.resourceInSessionTenant

/-- An identity outside every population cannot act. -/
theorem cannotActWithoutPopulationMembership (noPopulation : ∀ pop, ¬ p.inPopulation s.identityId pop) : ¬ CanAct p clientRule s x a :=
  fun grant => noPopulation s.actingAs grant.populationMember

/-- A disabled product denies the action. -/
theorem disabledProductDeniesAction (h : ¬ p.productEnabled s.tenant (productFor a)) : ¬ CanAct p clientRule s x a :=
  fun grant => h grant.productEnabledForAction

/-- An inactive identity cannot act. -/
theorem inactiveIdentityDeniesAction (h : ¬ p.identityActive s.identityId) : ¬ CanAct p clientRule s x a :=
  fun grant => h grant.identityActive

/-- Staff must have verified MFA to act. -/
theorem staffRequiresMFA (isStaff : p.inPopulation s.identityId .staff) (grant : CanAct p clientRule s x a) : s.verifiedMFA :=
  grant.meetsMfaRequirement (Or.inl isStaff)

/-- A staff session holding two distinct roles in its tenant is denied. -/
theorem distinctStaffRolesDenyStaffAction {r1 r2 : StaffRole}
    (staff : s.actingAs = .staff) (different : r1 ≠ r2)
    (one : HasStaffRoleInTenant p s.identityId s.tenant r1)
    (two : HasStaffRoleInTenant p s.identityId s.tenant r2) : ¬ CanAct p clientRule s x a :=
    fun grant => different (grant.uniqueStaffRole staff r1 r2 one two)

/-- Distinct roles in one tenant violate the uniqueness invariant. -/
theorem distinctStaffRolesInTenantViolateUniqueness {i t} {r1 r2 : StaffRole}
    (different : r1 ≠ r2)
    (one : HasStaffRoleInTenant p i t r1)
    (two : HasStaffRoleInTenant p i t r2) : ¬ AtMostOneStaffRolePerIdentityPerTenant p :=
    fun ok => different (ok i t r1 r2 one two)

/-- Without an applicable individual grant, a role must authorize the action. -/
theorem canActRequiresRoleWithoutIndividualPermission
    (grant : CanAct p clientRule s x a)
    (none : ∀ perm, p.permissionAllows perm a → ¬ IndividualPermission p s.actingAs s.identityId s.tenant perm)
    : RoleAllows p s.actingAs s.identityId s.tenant a := by
    obtain ⟨perm, held, allows⟩ := grant.effectivePermission
    exact ⟨perm, held.resolve_right (none perm allows), allows⟩

end Consequences

/-! ## Policy edits -/

/-- Add one tenant to a group, preserving everything else. -/
def addTenantToGroup (p : Policy) (tenant : TenantId) (group : ClientGroupId) : Policy :=
  { p with tenantInGroup := fun t g => p.tenantInGroup t g ∨ (t = tenant ∧ g = group) }

/-- Remove an identity's membership in a tenant. -/
def removeTenantMembership (p : Policy) (i : IdentityId) (t : TenantId) : Policy :=
  { p with identityMemberOfTenant := fun i' t' =>
      p.identityMemberOfTenant i' t' ∧ (i' ≠ i ∨ t' ≠ t) }

/-- Offboard a staff member: leave the staff population, lose staff assignments
    and staff individual grants. -/
def offboardStaffIdentity (p : Policy) (i : IdentityId) : Policy :=
  { p with
    inPopulation := fun i' pop => p.inPopulation i' pop ∧ (i' ≠ i ∨ pop ≠ .staff)
    individualGrant := fun cap who t perm => match cap with
      | .client => p.individualGrant .client who t perm
      | .staff  => p.individualGrant .staff who t perm ∧ who ≠ i
    staffAssignment := fun i' assignment => p.staffAssignment i' assignment ∧ i' ≠ i }

section Edits

variable {p : Policy} {s : Session} {x : Resource} {a : Action}
  {clientRule : IdentityId → Resource → Action → Prop}

/-- Removing tenant membership denies client actions in that tenant. -/
theorem removedTenantMembershipDeniesClientAction (isClient : s.actingAs = .client) :
    ¬ CanAct (removeTenantMembership p s.identityId s.tenant) clientRule s x a := by
  intro grant
  have h := grant.canReachTenant
  simp [CanReachTenant, removeTenantMembership, isClient] at h

/-- Removing membership in one tenant preserves membership in others. -/
theorem removeTenantMembershipPreservesOtherTenants {i t1 t2} (different : t2 ≠ t1) :
    (removeTenantMembership p i t1).identityMemberOfTenant i t2 ↔
      p.identityMemberOfTenant i t2 := by
  simp [removeTenantMembership, different]

/-- Offboarded staff cannot reach any tenant as staff. -/
theorem staffOffboardingRevokesStaffReach (i : IdentityId) (t : TenantId) :
    ¬ CanReachTenant (offboardStaffIdentity p i) .staff i t := by
  rintro ⟨_, _, assignment, _⟩
  exact assignment.2 rfl

/-- Offboarding denies every staff action of the offboarded identity. -/
theorem staffOffboardingDeniesStaffAction (staff : s.actingAs = .staff) :
    ¬ CanAct (offboardStaffIdentity p s.identityId) clientRule s x a := by
  intro grant
  exact staffOffboardingRevokesStaffReach s.identityId s.tenant (staff ▸ grant.canReachTenant)

/-- Offboarding a staff identity preserves its client access. -/
theorem staffOffboardingPreservesClientAccess
    (isClient : s.actingAs = .client)
    (grant : CanAct p clientRule s x a) :
    CanAct (offboardStaffIdentity p s.identityId) clientRule s x a := by
  have notStaff : s.actingAs ≠ .staff := by simp [isClient]
  refine { grant with
    populationMember := ⟨grant.populationMember, Or.inr notStaff⟩
    canReachTenant := ?_
    uniqueStaffRole := fun staff => absurd staff notStaff
    meetsMfaRequirement := fun required =>
      grant.meetsMfaRequirement (required.imp_left And.left)
    effectivePermission := ?_ }
  · simpa [CanReachTenant, isClient, offboardStaffIdentity] using grant.canReachTenant
  · simpa [PermissionAllowsAction, EffectivePermission, IndividualPermission,
      RolePermission, isClient, offboardStaffIdentity] using grant.effectivePermission

end Edits

end IAM
