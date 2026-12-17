# Lean for programmers

Companion code for the article series *Lean for programmers*, plus other Lean
examples and models. Each project lives in its own directory under
`LeanForProgrammers/` with its own README.

## Contents

| Directory | What it is |
|---|---|
| [`LeanForProgrammers/IAM`](LeanForProgrammers/IAM/README.md) | [Part I — Saying more with types](https://gorodinski.com/blog/2026/12/07/lean-for-programmers-i-saying-more-with-types/): a multi-tenant IAM model, a role resolver, and proofs that it matches the rules |
| [`LeanForProgrammers/CompleteCalm`](LeanForProgrammers/CompleteCalm/README.md) | Formal model of Complete CALM (starting with the basic definitions), developed for teaching Lean and building toward executable distributed-system specs |
| [`LeanForProgrammers/Examples`](LeanForProgrammers/Examples) | Small standalone examples used in the articles |

## Building

Install Lean via [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

CI builds everything with `lake build --wfail`, so warnings fail the build.

Open the project in VS Code with the Lean 4 extension and put your cursor on a
tactic to see the goal it leaves behind.

## License

[Apache-2.0](LICENSE)
