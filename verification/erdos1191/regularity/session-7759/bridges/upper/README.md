# Canonical finite endpoint upper bound

Session `sess-20261211-2243-7759`. The source is
`lemmas/EndpointMassUpper7759.lean`, SHA-256
`fcd77adbe4cbdbaebd0d3812122ec388d89ee47fff2d98589bbc79a8d474bf47`.

The public theorem `EndpointMassUpper7759.endpointMass_upper` proves, for every
natural code `b` and every natural horizon `N`,

```
endpointMass b N ≤ population b (2*N) * markWeight b N.
```

All three quantities are the frozen canonical definitions in
`EndpointWeightCore7759`. In particular the sum is over labels 1 through N,
the actual integer weight is `Nat.sqrt (N / b d)`, and the positive marks are
the unchanged `EndpointGapInvolution.Mark` from session 3727.

`EndpointMassUpper7759.endpointMass_upper_of_consistent` gives exactly the same
conclusion under the original `EndpointGapInvolution.Consistent b` premise.
The upper bound is in fact a general counting fact and does not require
consistency. It uses no extra Sidon, cardinality, injectivity, density or
pointwise bound as an assumption.

## Proof

Labels with `b d = 0` or `N < b d` have actual weight zero. Keep the other labels,
so `0 < b d ≤ N`. Each retained positive label d maps to the pair `(b d, b d+d)`.
Both entries are canonical marks by the original `lowerMark` and `upperMark`.
The first is at most N and the second at most 2N. The pair map is injective:
its first coordinate and the difference of its coordinates recover d.

The retained labels have no repetitions. Their image therefore has no
repetitions and lies in the rectangle `markPrefix b N × markPrefix b (2*N)`.
The verified Core weighted-subset lemma bounds the image's lower-coordinate
weight by that of the entire rectangle. A direct list induction shows that
the latter is exactly the right-hand side of the theorem. Empty lists,
horizon zero and zero code entries are included.

This is the finite upper half of W96/6b31's endpoint sandwich. It does not
establish any asymptotic profile, registered bounded-means result or solution
of Erdős 1191(i). Original mark/consistency credit remains with session 3727;
the list/weight foundation is the shared session-7759 Core.

## Exact native verification

`receipt.json` binds all four source modules, their actual compiled objects,
the exact command lines, raw stdout/stderr, stream hashes, and axiom reports.
All sources are copied verbatim under `inputs/lemmas/`. The actual objects
are in `build/lemmas/`. All four modules compiled with
`-j1 -DElab.async=false -DwarningAsError=true` on Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; all compiler streams are empty.

The two public names passed a fresh axiom audit with exactly `propext`,
`Classical.choice` and `Quot.sound`. The independently invoked
`leanchecker -v lemmas.EndpointMassUpper7759` exited zero on the actual new
object. This targeted replay checks every declaration defined in that module
over its genuine compiled imports; it is not a fresh replay of all imported
Std declarations. The parent integration separately reviews the exact shared
Core and original dependency bytes.

Earlier parser, square-root simplification and filter-normalization
diagnostics are retained under their initial/attempt filenames. They are
separate from the final passed receipt. The final theorem source contains
no admissions or custom axioms. `stock_verdict` remains null because this is
a research-support result rather than an official registered-target submission.
