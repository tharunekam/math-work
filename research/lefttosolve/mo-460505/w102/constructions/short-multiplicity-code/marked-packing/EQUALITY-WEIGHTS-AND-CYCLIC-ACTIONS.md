# Equality forces 32 marks of weight three

Assume the full regular ternary ambient model has a short of weight 12. The [72-block packing bound](PIVOT-MARK-PAIRS.md) gives a nonpivot square sum at most 288. Equality is possible only if precisely 32 other shorts have positive weight and every one of them has weight three.

The heaviest-subset pair tests leave six possible histograms at square sum at least 288. The weight classes are listed in ascending order. Count blocks by composition c=(c₁,c₂,c₃,c₄), where cᵢ records the number of their points of weight i. The nonnegative counts X_c sum to 72, and their weighted sums against cᵢ equal 3i·nᵢ. Pair uniqueness bounds the weighted sums against cᵢcⱼ by nᵢnⱼ for unequal classes, and bounds the sums against binomial(cᵢ,2) by binomial(nᵢ,2). Compositions containing more members of a class than exist in the entire support are omitted.

| Counts n₁, n₂, n₃, n₄ | Square sum | Exact certificate result |
|---|---:|---:|
| 0, 0, 32, 0 | 288 | 72 blocks of four weight-three points pass |
| 10, 0, 22, 5 | 288 | Upper bound −1/4 |
| 9, 3, 19, 6 | 288 | Upper bound −9/4 |
| 12, 0, 20, 6 | 288 | Upper bound −7/2 |
| 10, 1, 20, 6 | 290 | Upper bound −7/2 |
| 8, 6, 16, 7 | 288 | Upper bound −4 |

Each negative row is a rational linear combination of equalities and pair upper bounds. Every coefficient left on the nonnegative variables X_c is nonnegative. Every multiplier on a pair upper bound is nonnegative. Thus the prescribed negative right side gives a contradiction. The [standard-library verifier](marked-weight-class-cuts.py) regenerates the complete list of high histograms, rebuilds each composition matrix and replays the [rational multipliers](marked-weight-class-duals.json). Only the optional discovery argument `--solve` requires SciPy. With uniform weight three, every positive mark has degree nine, each mark has exactly four positive nonneighbors, and every projected plane of nonpivot weight 12 has 21+3k disjoint partners, where k counts its tangent line neighbors.

## A projectivity cannot cycle these 32 marks

No ternary projectivity of a vector space of dimension at most seven has order divisible by 32. To see this, lift such a projectivity to an invertible matrix over F₃. Its order would be divisible by 32. Taking a suitable power removes the odd part of its order. The resulting matrix has 2-power order at least 32 and is diagonalizable over an algebraic closure because its order is prime to 3. At least one eigenvalue has order divisible by 32. That eigenvalue belongs to a finite extension of degree d at most seven, forcing 32 to divide 3ᵈ−1. For d=1 through 7, the residues of 3ᵈ modulo 32 are 3, 9, 27, 17, 19, 25 and 11. This proves the assertion.

In particular any putative model with a cyclic regular permutation of the 32 positive nonpivot marks must realize the generator by a permutation that does not extend to an ambient projectivity. F₃ has trivial field automorphism group, so the same applies to projective semilinear symmetries. The separate [six-generator obstruction](CYCLIC-MARKED-PACKING-EXCLUSION.md) excludes its specified labelled packing under every ambient realization, including one with no cyclic symmetry of the ambient space.
