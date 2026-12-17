# Complete CALM

A Lean 4 formalization of J. M. Hellerstein, *Complete CALM: A Unified Criterion for Coordination* ([arXiv:2602.09435](https://arxiv.org/abs/2602.09435)), developed with three goals in mind:

1. **Formalize Complete CALM in Lean** — machine-checked definitions and proofs of the core theory (Functional CALM, Complete CALM, commitments, Complete CAP, and beyond).
2. **Teach Lean to programmers** — clear, self-contained definitions and proofs written in the same style as [`LeanForProgrammers/IAM`](../IAM/README.md).
3. **Add computational content** — refine the propositional specification layer with executable transitions, decision procedures, and verified transformations as a foundation for the Cohesive distributed system compiler.

## Layout

```
LeanForProgrammers/
  CompleteCalm/
    Basic.lean   -- specifications, states, events, runs, consistency, legality,
                    Lifted Monotonicity, and row-consistency
```

## Definitions in [`Basic.lean`](Basic.lean)

| Paper | Lean | What it models |
|---|---|---|
| Defs 1, 5, 16 | `Spec`, `Spec.IsFunctional`, `Spec.ofFun`, `Spec.fiber` | Partially ordered I/O specifications (relational and functional) |
| Def 3, Eq. 2 | `State`, `Spec.Valid`, `Spec.canon`, `Spec.sel` | Specification states and remainder tables |
| Defs 4, 9, 11, 49; Eqs. 3, 5 | `Event`, `Step`, `Steps`, `emitted` | Input/output events and finite transition sequences |
| §3.2, Prop. 16 | `Legal`, `CFStep`, `Spec.Run.CommitmentFree` | Lifted output legality and commitment-free transitions |
| Defs 13–15 | `Spec.Run`, `Spec.ConfluentAt`, `Spec.Consistent` | Canonical runs, confluence, and consistency |
| Defs 18–21 | `JointRefines`, `DirectedSet`, `Spec.RelMonotone`, `Spec.DirectedFibers`, `Spec.LiftedMonotone`, `Spec.RowConsistent`, `Spec.PairwiseRowConsistent` | Order-theoretic characterizations of consistency |

## Next steps

* Port and refine the core proofs (Lemma 1, Survivor test, Complete CALM, commitments, Functional CALM, Complete CAP).
* Add runnable examples and teaching notes alongside the proofs.
* Introduce executable / decidable specification layers proved sound and complete against `Spec`.
