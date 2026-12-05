# Lengths outside an algebraically independent squared-distance palette

Let `A` be an arbitrary finite planar set, `n = |A|`, and `v` any family of real numbers algebraically independent over the rationals. Let `d` count the realized positive lengths whose **squares** are outside the range of `v`. The palette may be empty or infinite.

The graph of the covered pairs is (K₄)-free by the planar Gram determinant. Its graph therefore has at most `floor(n²/3)` edges. The remaining unordered pairs belong to the `d` omitted distance classes. If `M` is the largest omitted multiplicity, using zero for an empty omission set, then

```text
choose(n,2) − floor(n²/3) ≤ M · d.
```

The required Lean statements are `IndependentDistanceClique.clique_card_le_three` at W50 commit `8fcd6b095bed6719e80d7a822b571b8a2c38eeb4` and `IndependentPaletteDeficit.budget_max`, `.three_part_count`, and `.explicit_deficit` in evidence commit `84373c2bc2f662beae3193f0f6657d8fe40707ac`. The first graph inequality uses Mathlib's finite Turán theorem. [Mathlib's Turán development](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.lean)

## Absolute multiplicity bound

At a fixed distance, write `e` for its unordered multiplicity and `a(x)` for the number of neighbours of site `x`. The degree sum is `2e`. Each ordered pair of different endpoints has at most two common neighbors. Its two equal-radius circles have distinct centers and intersect in at most two points. Double-counting first by center, then by endpoints, gives

```text
Σₓ a(x)(a(x)−1) ≤ 2n(n−1).
4e² ≤ n Σₓ a(x)² ≤ 2ne + 2n²(n−1).
```

This is the common-neighbor argument for the unit-distance problem and a special case of the complete-bipartite-subgraph method. The Lean development derives the displayed constant from the existing planar circle intersection theorem and finite Cauchy–Schwarz. [Erdős, 1946, Theorem 2](https://users.renyi.hu/~p_erdos/1946-03.pdf) · [Kővári, Sós and Turán, 1954](https://doi.org/10.4064/cm-3-1-50-57)

For `n ≥ 1` the positive root of the quadratic is `n(1+sqrt(8n−7))/4`. Its exact integer rounding, including `n=0`, is

```text
C(n) = floor((n + floor_sqrt(n² · (8 · max(n−1,0) + 1))) / 4).
```

Whenever `C(n)>0`, it follows that `d ≥ ceil((choose(n,2) − floor(n²/3))/C(n))`. The finite integer inequality holds for all n with natural subtraction. As n increases, this lower bound grows as `(√2/6)√n`.

| n | Edge deficit | C(n) | Minimum omitted length count from this bound |
|---:|---:|---:|---:|
| 10 | 12 | 23 | 1 |
| 100 | 1617 | 729 | 3 |
| 1000 | 166167 | 22600 | 8 |
| 10000 | 16661667 | 709575 | 24 |

The single-distance source is `incidence/SingleDistanceCodegrees.lean`, SHA-256 `f6002060d5c457a05d305191383fd5453d2f00a8ae43b270a3190700881883ba`. Its source commit is `74dad708beea7743d1ce19dcc195d6cfeb6132f8`. The two pinned Lean checks are [single-distance](https://github.com/tharunekam/math-work/actions/runs/47577584581/job/145854352897) and [combined palette](https://github.com/tharunekam/math-work/actions/runs/47577869750/job/145855271320). Exact finite arithmetic checks are recorded separately from these kernel verdicts.
