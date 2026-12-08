type TenantId = number;
type ClientGroupId = number;
type StaffRole = "support" | "accountManager" | "dispatcher" | "compliance" | "superAdmin";

type Scope =
  | { kind: "all" }
  | { kind: "clients"; tenants: TenantId[] }
  | { kind: "group"; id: ClientGroupId };

type Assignment = { role: StaffRole; scope: Scope };

type StaffRoleInputs = {
  assignments: Assignment[];
  groups: ClientGroupId[];
};

function covers(t: TenantId, groups: ClientGroupId[], scope: Scope): boolean {
  switch (scope.kind) {
    case "all": return true;
    case "clients": return scope.tenants.includes(t);
    case "group": return groups.includes(scope.id);
  }
}

//@ ensures forall(r, r in \result ==> exists(j, 0 <= j && j < inputs.assignments.length && inputs.assignments[j].role == r && covers(t, inputs.groups, inputs.assignments[j].scope)))
//@ ensures forall(j, 0 <= j && j < inputs.assignments.length && covers(t, inputs.groups, inputs.assignments[j].scope) ==> inputs.assignments[j].role in \result)
//@ ensures forall(i, forall(j, 0 <= i && i < j && j < \result.length ==> \result[i] != \result[j]))
export function resolveStaffRoles(t: TenantId, inputs: StaffRoleInputs): StaffRole[] {
  const roles: StaffRole[] = [];
  let cursor = 0;
  while (cursor < inputs.assignments.length) {
    //@ invariant 0 <= cursor && cursor <= inputs.assignments.length
    //@ invariant forall(r, r in roles ==> exists(j, 0 <= j && j < inputs.assignments.length && inputs.assignments[j].role == r && covers(t, inputs.groups, inputs.assignments[j].scope)))
    //@ invariant forall(j, 0 <= j && j < cursor && covers(t, inputs.groups, inputs.assignments[j].scope) ==> inputs.assignments[j].role in roles)
    //@ invariant forall(i, forall(j, 0 <= i && i < j && j < roles.length ==> roles[i] != roles[j]))
    const assignment = inputs.assignments[cursor];
    if (covers(t, inputs.groups, assignment.scope) && !roles.includes(assignment.role)) {
      roles.push(assignment.role);
    }
    cursor++;
  }
  return roles;
}
