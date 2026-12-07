# Lean for programmers

Companion code for the article series *Lean for programmers*, starting with
**Part I — Saying more with types**.

The running example is a model of multi-tenant identity and access management
(IAM): when may a session perform an action on a resource? We state the rules as
propositions, implement a role resolver, and prove that the resolver returns
exactly the roles the rules specify.

## Layout

```
LeanForProgrammers/
  IAM/
    Model.lean          -- the propositional model: Policy, Scope, CanAct, R1–R5, P1
    RoleResolver.lean   -- resolveStaffRoles and its proofs: P3, P4, P5
    GroupOverlap.lean   -- Alice's group edit: P2, and rejecting the edit instead
  Examples/
    DependentTypes.lean -- types that depend on values (RoleType, rolesFor, Vector)
    Propositions.lean   -- propositions vs. Booleans, evidence, Decidable, tactics
```

| Label | Statement | Where |
|---|---|---|
| R1–R5 | Authorization requirements | fields of `CanAct` in `IAM/Model.lean` |
| P1 | Cross-tenant requests are denied | `resourceTenantMismatchDeniesAction` |
| P2 | Extending group membership can revoke an authorization | `addingTenantToGroupDeniesExistingDispatch` |
| P3, P4 | The resolver is sound and complete, assuming A1 and A2 | `mem_resolveStaffRoles_iff` |
| P5 | The resolver returns no duplicates | `resolveStaffRoles_nodup` |

## Building

Install Lean via [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

Only `Examples/DependentTypes.lean` uses Mathlib (for `deriving Fintype`);
everything else uses Lean's standard library.

Open the project in VS Code with the Lean 4 extension and put your cursor on a
tactic to see the goal it leaves behind. To see the connection between
computation and proof, change the group case of `Scope.includesTenant` to always
return `false`: the resolver still runs, but `mem_resolveStaffRoles_iff` no
longer goes through.

## License

[Apache-2.0](LICENSE)
