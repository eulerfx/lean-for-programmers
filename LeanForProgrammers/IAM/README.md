# Part I — Saying more with types: IAM

Companion code for [**Part I — Saying more with types**](https://gorodinski.com/blog/2026/12/07/lean-for-programmers-i-saying-more-with-types/) of *Lean for programmers*.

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
| R1–R5 | Authorization requirements | fields of `CanAct` in [`Model.lean`](Model.lean) |
| P1 | Cross-tenant requests are denied | `resourceTenantMismatchDeniesAction` |
| P2 | Extending group membership can revoke an authorization | `addingTenantToGroupDeniesExistingDispatch` |
| P3, P4 | The resolver is sound and complete, assuming A1 and A2 | `mem_resolveStaffRoles_iff` |
| P5 | The resolver returns no duplicates | `resolveStaffRoles_nodup` |

Only [`Examples/DependentTypes.lean`](../Examples/DependentTypes.lean) uses
Mathlib (for `deriving Fintype`); everything else uses Lean's standard library.

## Things to try

To see the connection between computation and proof, change the group case of
`Scope.includesTenant` to always return `false`: the resolver still runs, but
`mem_resolveStaffRoles_iff` no longer goes through.

The [TypeScript resolver example](typescript/README.md) includes differential tests against the Lean resolver and the LemmaScript verification results.
