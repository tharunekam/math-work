# A common physical selector on the six-generator sharp hull of U34

Let P be the normalized original price cone U34 on the twelve physical Vega16 sites of mask 22526, and let C be the convex hull of its sharp generators numbered 222, 223, 227, 228, 232 and 233, in that order. The dimension of C is five. For any x in C, any y in P, and every 0≤t≤**11/283**, the capacity (1−t)x+ty has a half of unordered energy at most 1/50. The energy can be made strictly smaller whenever ty has a positive contribution from a nonsharp generator. At points in C, the earlier rigidity theorem gives equality exactly for a complete five-cycle blow-up with five equally weighted classes.

Several centers admit substantially larger radii.

| Chosen center x | Largest t certified here against all y in P |
|---|---:|
| Original ray 222 | 14/95 |
| Original ray 223 | 41/262 |
| Original ray 227 | 12/59 |
| Original ray 228 | 11/283 |
| Original ray 232 | 2/11 |
| Original ray 233 | 3/37 |
| Average of all six sharp rays | 245/1061 |
| (614/1091) v₂₂₇ + (477/1091) v₂₃₂ | **578/1669** |

The construction also proves strict sparsity in every convex combination containing some nonsharp generator from any one of 116 explicit compatible groups and arbitrary mass anywhere on C. The groups partition all 1,342 nonsharp generators. The largest group contains 296. For 27 of the groups, the combined hull of C and the group has the full affine dimension eleven. More generally every set with all its pairs compatible gives the same result. Precisely 400,174 of the 899,811 nonsharp pairs pass this common-table requirement, giving all their joins with C.

## Literal halves and their coupling

Choose one of eight tables uniformly. Each table assigns one minimizing physical half to every sharp generator, and a conditional probability distribution of physical half endpoints to every other generator. Of the 10,784 generator/table assignments, only seven use more than one endpoint. At different generators, conditionally on the common table, use independent draws. At an arbitrary convex combination of capacities take the same convex combination of its sampled halves. It has mass one half and satisfies all twelve box constraints. On a diagonal the expected energy uses the actual second moment of the draw. Between different generators the product of conditional expectations is exact.

Let gᵢⱼ be one minus 50 times the expected mixed unordered coefficient. All six sharp rows are nonnegative against all 1,348 physical generators. Every one of the 1,342 remaining diagonal entries is strictly positive. The verifier reconstructs 10,791 literal half terms, binds the graph to its original adjacency, and computes all 907,878 distinct-generator coefficients in bounded signed integer arithmetic. For a pair-compatible group all its mixed slacks are nonnegative. A positive coefficient on any one of its nonsharp generators gives a strictly positive diagonal contribution.

## The bound in every radial direction

Put bᵢ=∑ₐ xₐ gₐᵢ for a sharp-center presentation x, and let yᵢ be barycentric coordinates of the arbitrary direction. All bᵢ are nonnegative. For t>0 the two terms involving y, after division by t², have the lower bound

```text
sum(i,j) yᵢ yⱼ [gᵢⱼ + ((1−t)/t)(bᵢ+bⱼ)].
```

The pure-center term is nonnegative. Only pairs with gᵢⱼ<0 need a comparison, and both indices of such a pair are nonsharp. Thus it suffices that t/(1−t)≤(bᵢ+bⱼ)/(−gᵢⱼ) on every such pair. The checker verifies these inequalities exactly using their integer numerators. Bounds valid at all six sharp generators extend to every convex combination of them, because b is linear in the chosen center. A nonsharp direction with positive mass contributes its strictly positive actual diagonal even at the reported radius.

The largest radius obtained by these pairwise absorption tests for this fixed eight-table witness and any center in C is exactly 578/1669. The displayed 614:477 center attains the bound. For the upper bound on this certificate, use the two tested bad pairs (1266,857) and (1328,857), with weights 819/1091 and 272/1091. The resulting average upper bounds on t/(1−t), evaluated in order at the six possible pure centers, are (396,312,578,232,578,474)/1091. This restricts every center to t/(1−t)≤578/1091; the physical theorem may hold over a wider range.

Run `python verify_common_sharp_atlas.py common-sharp-atlas-34.json` in the original source directory with NumPy; the complete expected output is in `common-sharp-atlas-34-replay.json`. The procedure reconstructs every compatible pair, the deterministic partition, its hash, all full-dimensional rank witnesses and both sides of the two-variable optimization. [Original sharp-hull equality and physical labeling](https://github.com/tharunekam/math-work/commit/5d0529081ab9045d0afb0752b439e18b57b8ca38)
