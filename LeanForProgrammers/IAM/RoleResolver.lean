import LeanForProgrammers.IAM.Model

/-!
# Computing effective staff roles

The computational model: `resolveStaffRoles` determines an identity's effective
staff roles in a tenant from assignments and group memberships (as they might be
read from a database). We then prove it agrees with the propositional model,
`HasStaffRoleInTenant`, under two assumptions about its inputs:

* **A1** — `inputs.assignments` lists exactly the identity's assignments in the policy.
* **A2** — `inputs.groups` lists exactly the groups containing the tenant.

Properties:

* **P3 — Soundness.** Every returned role is justified by the policy.
* **P4 — Completeness.** Every role the policy justifies is returned.
* **P5 — No duplicates.** The result contains each role at most once.

Try changing the group case of `Scope.includesTenant` to always return `false`:
the resolver still runs, but `mem_resolveStaffRoles_iff` no longer goes through.
-/

namespace IAM

/-- Inputs for resolving one identity's staff roles in one tenant. -/
structure StaffRoleInputs where
  /-- Staff role assignments for this identity. -/
  assignments : List Assignment
  /-- Groups containing the target tenant. -/
  groups      : List ClientGroupId

/-- The distinct roles of all assignments covering tenant `t`. -/
def resolveStaffRoles (t : TenantId) (inputs : StaffRoleInputs) : List StaffRole :=
  coveringAssignments inputs.assignments (fun _ g => inputs.groups.contains g) t
  |> List.map Assignment.role
  |> List.eraseDups

/-! ## Alice, before and after tenant 1 joins group 7 -/

def aliceBefore : StaffRoleInputs :=
  { assignments := [⟨.dispatcher, .direct ⟨1⟩⟩,
                    ⟨.compliance, .group ⟨7⟩⟩]
    groups := [] }

def aliceAfter : StaffRoleInputs := { aliceBefore with groups := [⟨7⟩] }

#eval resolveStaffRoles ⟨1⟩ aliceBefore
/- [IAM.StaffRole.dispatcher] -/
#eval resolveStaffRoles ⟨1⟩ aliceAfter
/- [IAM.StaffRole.dispatcher, IAM.StaffRole.compliance] -/

example : resolveStaffRoles ⟨1⟩ aliceBefore = [.dispatcher] := by decide
example : resolveStaffRoles ⟨1⟩ aliceAfter = [.dispatcher, .compliance] := by decide

/-! ## The theorem that connects the two models -/

/-- P3 and P4, assuming A1 and A2. -/
theorem mem_resolveStaffRoles_iff
    (p : Policy)
    (i : IdentityId)
    (t : TenantId)
    (inputs : StaffRoleInputs)
    (assignments_exact : ∀ r s, ⟨r, s⟩ ∈ inputs.assignments ↔ p.assignedStaffRoleInScope i r s)
    (groups_exact : ∀ g, g ∈ inputs.groups ↔ p.tenantInGroup t g)
    (r : StaffRole) : r ∈ resolveStaffRoles t inputs ↔ HasStaffRoleInTenant p i t r := by
  /- Split the equivalence into its two implications. -/
  constructor

  /- (→) P3 — Soundness: if r is in the output, the policy justifies it. -/
  · intro h1
    /- Membership after deduplication and mapping means some filtered
       assignment has role r. -/
    rw [resolveStaffRoles, coveringAssignments, List.mem_eraseDups, List.mem_map] at h1
    /- Extract the assignment, filtered membership and role equality. -/
    obtain ⟨⟨role, scope⟩, hFiltered, hRole⟩ := h1
    /- Restate the projection equality, then substitute the returned role. -/
    change role = r at hRole
    subst role
    /- The assignment was in the input and passed the coverage test. -/
    obtain ⟨hAssigned, hCovers⟩ := List.mem_filter.mp hFiltered
    /- Supply the scope witness and translate input membership into policy
       assignment evidence. Leave scope coverage as a goal. -/
    refine ⟨scope, (assignments_exact r scope).mp hAssigned, ?_⟩
    /- Prove coverage separately for each scope constructor. -/
    cases scope with
    | all => trivial
    | clients _ => simpa [Scope.includesTenant, Scope.covers] using hCovers
    | group g =>
      /- Translate group-list membership into policy group membership. -/
      apply (groups_exact g).mp
      simpa [Scope.includesTenant] using hCovers

  /- (←) P4 — Completeness: if the policy justifies r, the output contains it. -/
  · intro h2
    /- Extract the scope, policy assignment and coverage evidence. -/
    obtain ⟨scope, hAssigned, hCovers⟩ := h2
    /- Reduce output membership to membership in the mapped, filtered list. -/
    rw [resolveStaffRoles, coveringAssignments, List.mem_eraseDups, List.mem_map]
    /- Supply the assignment whose role is r, leaving membership open. -/
    refine ⟨⟨r, scope⟩, ?_, rfl⟩
    /- Prove input membership and the Boolean coverage test. -/
    apply List.mem_filter.mpr
    refine ⟨(assignments_exact r scope).mpr hAssigned, ?_⟩
    /- Translate propositional coverage into executable coverage. -/
    cases scope with
    | all => rfl
    | clients tenants => simpa [Scope.includesTenant, Scope.covers] using hCovers
    | group g => simpa [Scope.includesTenant] using (groups_exact g).mpr hCovers

/-- A deduplicated list of staff roles has no duplicates. -/
private theorem staffRoleEraseDups_nodup (xs : List StaffRole) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons r rs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro h
      have hc := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      simp at hc
    · exact staffRoleEraseDups_nodup (rs.filter (fun s => !(s == r)))
termination_by xs.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- P5: The result contains no duplicate staff roles. -/
theorem resolveStaffRoles_nodup
    (t : TenantId) (inputs : StaffRoleInputs) :
    (resolveStaffRoles t inputs).Nodup := by
  unfold resolveStaffRoles
  exact staffRoleEraseDups_nodup _

end IAM
