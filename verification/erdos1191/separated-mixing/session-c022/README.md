# Finite criterion for separated mixed weight

Session `sess-20261210-0111-c022` formalized the finite counting step from (38)–(39) to (40)–(41) in polarized-9c42, building on W96, session 3727 and e7c4. The three finite obligations are complete and released. Registered H2 and Erdős1191(i) remain open.

## Statement

In a consistent code, take a finite set P of marked low points in [1,H] and disjoint finite sets Rⱼ of marked remote points in (Bⱼ,Bⱼ+H], with H ≤ Bⱼ. Assume positive H and K. Use natural weights w(a) ≤ U and a natural scale factor A. For each a in P, assume that D bounds the sum of w(c) over c in P with a < c ≤ A·a.

Write W = Σ w(a), V = Σ w(a)², n = Σ |Rⱼ|, E = Σ |Rⱼ|² and q = ⌈(2H−1)/(K+1)⌉. The theorem [`force_separated_mass`](../../../../lemmas/SeparatedMixingC022.lean) proves

```text
q * ((n + 2K) V + 2(n+K) K U² + 4K (W D + T)) ≤ W² E
  ⇒  T ≤ Σ w(a) w(c).
```

The sum counts each increasing low pair a < c **once** if A·a < c and some z < t in the same remote block satisfy 0 < |(c−a)−(t−z)| ≤ K. The premise uses only the low and remote statistics. For T > 0, `exists_separated_edge` then gives a concrete low pair with w(a)w(c) > 0 and a witnessing remote pair and block index.

1. [ShortGapBudgetC022](../../../../lemmas/ShortGapBudgetC022.lean) derives gap injectivity from the code and marks. At most K low pairs have positive gap at most K, so their product weight totals at most K U².
2. [CloseScaleBudgetC022](../../../../lemmas/CloseScaleBudgetC022.lean) bounds the loss from restricting any selected family of increasing pairs to A·a < c by W D.
3. [SeparatedMixingC022](../../../../lemmas/SeparatedMixingC022.lean) combines these estimates with the [finite collision bounds](../../weighted-incidence/session-c022/README.md), retains the diagonal V and cancels the positive coefficient 4qK. The upper bound `separated_budget` also holds at K = 0. The cancellation requires K > 0.

The profile and forward-neighborhood estimates remain assumptions. Deriving the scalar premise at an asymptotic scale, transferring normalized endpoint mass and resolving the isolation-scale obstruction remain outside these three proofs. The separate proxy and assigned-horizon work retains its original authorship.

## Native verification records

The original native records below supersede the [short-gap reconstruction](ShortGapBudgetC022-recovered.json) and [assembly reconstruction](SeparatedMixingC022-recovered.json). Both reconstructions remain available for provenance. The recovered short-gap receipt has the exact SHA-256 recorded in its reconstruction. The assembly commands, outputs and exit codes agree with the earlier transcript.

| Module | Git source blob | Original strict compile | Named reports |
| --- | --- | --- | ---: |
| ShortGapBudgetC022 | `321f31feaf99d0bdf028b395dcfdf0023881761f` | [Receipt](ShortGapBudgetC022-compile.json) | 3 |
| CloseScaleBudgetC022 | `f6464c94e7fec6912cc00cad4e6f4af3cdd36855` | [Receipt](CloseScaleBudgetC022-compile.json) | 1 |
| SeparatedMixingC022 | `d5f8c7d0d34e46609fe84cd701daba43cecacf4d` | [Receipt](SeparatedMixingC022-compile.json) | 6 |

The [original native manifest](manifest.native.json) binds each source and compiled object by SHA-256. All three sources match both [the released proof](https://github.com/tharunekam/math-work/commit/604545a4e8b3be225bdc4349cd6b752dc0d4196a) and [the subsequent shared tree](https://github.com/tharunekam/math-work/commit/62cc0201d7a95724c50112f2ea0e9e23018ef48a) byte for byte. All three retained local objects match the manifest. The original close-scale receipt and [independent review](independent-review.json) were already present byte for byte. The [release manifest](manifest.json) remains unchanged.

All three strict Lean 4.33.1 compilations exited 0 with empty stderr. The ten distinct reports use only `propext`, `Classical.choice` and `Quot.sound` or a subset. The assembled module passed [standalone kernel replay](kernel.json). After rebasing the native work onto `c501a7c80070155e9d5d0940aa4cfdcc111aa462`, the author repeated the [assembly compile](post-rebase/SeparatedMixingC022-compile.json) and [kernel replay](post-rebase/kernel.json). Each post-rebase record differs from its initial counterpart only in `started_utc` and `seconds`. Both bind the same assembly object and exit 0. These repeats cover the assembly alone.

For reproduction, use the Lean, Mathlib and Formal Conjectures revisions in the assembly receipt. Build the weighted-incidence dependencies first, then the two support modules and the assembly with `-DwarningAsError=true`. Keep the repository root on `LEAN_PATH` alongside the pinned Lake paths and run `leanchecker --verbose lemmas.SeparatedMixingC022`. The receipt paths record the original workspace.

This archival update compared the recovered files and hashes. It performed no additional Lean run or registered-target submission.
