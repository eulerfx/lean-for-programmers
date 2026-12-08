# Checking the TypeScript role resolver

From the repository root, with the project’s Lean toolchain and Node.js 24 or later:

```sh
lake build
node LeanForProgrammers/IAM/typescript/differential.mjs
```

The test imports `resolveStaffRoles` from `resolver.ts` and sends the same fixtures to
`IAM.resolveStaffRoles` in Lean. It compares the complete role arrays, including their order, and checks the TypeScript array for duplicates. The 325 fixtures include Alice before and after the group change, repeated roles, empty inputs, and a role whose first assignment misses the tenant but whose later assignment covers it.

## Verify the same resolver

With Dafny 4.11.0 and its solver installed, put `dafny` on PATH and run from the repository root:

```sh
npx --yes --package=lemmascript@0.6.18 lsc check --backend=dafny LeanForProgrammers/IAM/typescript/resolver.ts
```

LemmaScript translates the TypeScript used by the differential tests. The TypeScript annotations state soundness, completeness, and duplicate-freedom. The companion `resolver.dfy` adds a specification of insertion order: after scanning a prefix of assignments, the result contains the covering roles in order of first covering occurrence. Its loop invariant connects the running array to that prefix. LemmaScript regenerates `resolver.dfy.gen` as the translation baseline. Keep both Dafny files alongside the source.

The verified loop appends a role only when its assignment covers the tenant and the role is absent. It avoids the [Set spread translation issue](https://github.com/midspiral/LemmaScript/issues/455). The verified module uses numeric ID aliases and an explicit union of five staff-role literals. The intended ID domain for comparison with Lean is nonnegative safe integers; the Dafny backend models the identifiers as integers. The proof concerns the supplied assignments and memberships. Database query correctness remains a separate assumption.
