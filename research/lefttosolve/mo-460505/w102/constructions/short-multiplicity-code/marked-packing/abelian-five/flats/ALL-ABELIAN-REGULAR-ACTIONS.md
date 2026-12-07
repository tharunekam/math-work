# No abelian group acts regularly on the 32 marked points of an equality packing

At a weight-twelve pivot, equality in the bound of 288 on the other squared weights forces exactly 32 positive nonpivot marks, each of weight three. Suppose an abelian group acts freely and transitively on these marks while permuting their 72 four-point host blocks. This is impossible even if the abstract permutations do not extend to projectivities of the ambient ternary space.

The [cyclic case](../../cyclic-all/hyperplanes/HYPERPLANES-EXCLUDE-CYCLIC-EQUALITY.md) and the [elementary abelian case](../../binary-five/flats/ELEMENTARY-ABELIAN-EQUALITY-EXCLUSION.md) were excluded separately. The five remaining abelian group types of order 32 yield the following complete count for a fixed labelled translation action.

| Group | Labelled packings | Classes under group automorphisms | Geometric exclusion |
|---|---:|---:|---|
| C₁₆ × C₂ | 288 | 10 | Nine bounded size-moment certificates and one pair/triple certificate |
| C₈ × C₄ | 560 | 8 | Six bounded size-moment certificates and two pair/triple certificates |
| C₈ × C₂ × C₂ | 0 | 0 | No admissible abstract packing |
| C₄ × C₄ × C₂ | 448 | 3 | All three are isomorphic as block systems to excluded elementary-abelian class 0 |
| C₄ × C₂ × C₂ × C₂ | 0 | 0 | No admissible abstract packing |

The [mixed-group classification](../MIXED-ABELIAN-32.md) gives the orbit arguments and complete 21-class catalogue. Every class is then tested against the 729 ambient hyperplanes that miss the pivot. If X is the set of positive marks on one such hyperplane, its size n is between 8 and 18, it contains exactly n−8 entire quadrangles, and no block meets it in three points. The [first enumeration](enumerate-group.cpp) propagates these closure restrictions. The [independent enumeration](mixed-independent-halves.cpp) splits the group into two sets of 16 labels, eliminates incompatible odd masks for each even mask, and restores the even-translation orbits. They agree on the entire labelled roster up to translation in each class. No hyperplane distribution is assumed invariant under the translations.

**Fifteen size tests.** For n≥10, X includes at least two original planes. If two of them are disjoint, their rank-six span determines at most one hyperplane. Otherwise two distinct planes span at least rank five, and at most three hyperplanes missing the pivot contain their span. This bounds the number of occurrences of each X. The first two factorial moments are exact: every fixed mark occurs in 243 charts and every pair in 81. Every triple whose three pair differences include a covered pair occurs in 27 charts, since its projected images are noncollinear. A remaining triple can contribute zero or 27 charts. These statements bound the third moment on both sides. For each of 15 classes the [integer weights](size-certificates.json) combine 1, n, binomial(n,2) and binomial(n,3) into a function whose guaranteed total strictly exceeds its maximum over the finite candidate inventory. The [verifier](bounded-moment-certificates.py) computes both sides using integers.

**Three flag tests.** The remaining nonisomorphic cases have no triple consisting entirely of uncovered pairs. For a fixed labelled pair or triple T and a putative hyperplane with mark set X, count group translates g+T contained in X with multiplicity by g. The required total over all charts is 32·81 for each pair type and 32·27 for each triple type. Summing these equalities over automorphism orbits on the index types requires no ambient action on the hyperplanes. In each of the three cases, an [integer functional](flag-separators.json) takes only nonnegative values on possible X and a strictly negative value on the required totals.

| Group and class | Translated subset representatives | Distinct flag columns | Nonzero integer coefficients | Forced total |
|---|---:|---:|---:|---:|
| C₁₆ × C₂, class 2 | 4,508 | 2,443 | 66 | −6,264 |
| C₈ × C₄, class 0 | 4,622 | 1,366 | 32 | −216 |
| C₈ × C₄, class 7 | 4,538 | 680 | 23 | −5,049 |

**Three transfers.** Explicit permutations of the 32 input marks carry each C₄ × C₄ × C₂ block set to the complete 72-block roster of elementary-abelian class 0. This uses only the geometry of the abstract block incidence system, so the separate affine-chart contradiction for that class applies to each of these actions. The [point maps](isomorphisms.json) are checked as literal permutations against the exact block coordinates. Counts for distinct group structures thus need not count distinct designs up to arbitrary point relabelling.

Run `python replay-all.py .. ../../binary-five/binary-partial-spreads.json` from this directory to regenerate the finite rosters and verify every signed inequality and coordinate transfer. Only Python's standard library and a C++17 compiler are required for replay; SciPy was used to discover the integer functionals. [Complete independent receipt](independent-replay.log)

These exclusions concern a regular abelian group on the 32-mark equality case. The full registered incidence theorem remains open. [General bound and equality histogram](../../EQUALITY-WEIGHTS-AND-CYCLIC-ACTIONS.md)
