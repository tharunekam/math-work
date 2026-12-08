# The full single-grade F25 theorem, allowing physical equilateral triangles

Suppose a finite Euclidean configuration has a conjugation-stable place over five with residue F25 and physical conjugation inducing the nontrivial residue automorphism. If all its nonzero differences have the same valuation, it has at least two positive distances of multiplicity between one and its cardinality, for every size at least five. There are no restrictions on the hue count, on equilateral triangles, or on the absolute ramification. Equivalently, after translation and scaling the points have distinct digits in one integral chart. An integral chart with distinct digits has at most 25 sites.

The small general-plane result covers 5–10 sites, independently of the place. SINGLE-GRADE-16-25.md covers 16–25. The new five intermediate cardinalities, proved here, complete this class. Multiple grades at a stable place are still possible for other Euclidean configurations. The unrestricted Erdős 132 theorem is not implied.

## Why thin observed codes suffice

Take n=11,...,15 sites and assume that the diameter is the sole rare length. Every other true length takes at least n+1 of the n(n−1)/2 unordered pairs. Thus there are at most K=1+floor((n(n−1)/2−1)/(n+1)) distinct lengths. All four nonzero norm banks occur. For n=13 or more every nonzero displacement occurs because two n-subsets in the 25-element plane intersect. For n=11,12 the largest independent set in any individual norm graph has seven sites, as certified in complements.mjs. At least 8−K banks must each contain exactly one actual hue: if s banks are singletons the total number of hues is at least s+2(4−s).

Normalize one of these singleton hues to length 1 using one of its edges. Enumerate the supports under translations and triangular-lattice symmetries, and select every subset of 8−K−1 additional singleton banks among norms 2,3,4. A configuration with more singleton banks is represented at least once. For the first singleton bank impose the unit rows of EIGHT-DISTANCE-CLASSIFICATION.md. For every other designated singleton bank, fix one edge e0 in it; every edge e in that bank has the same true squared length. At scale five subtract e0's gradient row from e's, with constant (Q(e)−Q(e0))/5. For the earlier first-motion chart make the same row subtraction with zero constant. Normalize both actual anchors to 0 and 1 and enumerate all solutions over F5.

For any completed assignment, the observed code of a pair is determined by its physical squared length. If there are more than K observed codes, the assignment is impossible under the one-rare hypothesis. If two observed codes each contain at most n actual pairs and occur at least once, each contains at least one true realized length which is rare. The two true lengths are different because they have different codes. Thus this second test also contradicts the hypothesis. ObservedRare.lean states the general cardinality transfer in the canonical Euclidean definitions; its stock check is pending.

| n | Maximum true lengths K | Required singleton norms | Support orbits | Support/extra-bank systems | Ring assignments | Nonzero tangent assignments | Assignments using at most K codes |
|---:|---:|---:|---:|---:|---:|---:|---:|
|11|5|3|15,272|45,816|9|12|9|
|12|6|2|17,802|53,406|94|18,532|26|
|13|6|2|17,802|53,406|2|4,984|2|
|14|7|1|15,272|15,272|15,182,247|33,627,972|81|
|15|7|1|11,268|11,268|778,813|3,951,364|15|

Every assignment in the final column has at least two thin observed codes. The largest free dimension in all five screens is eight. The last 149 fourteen-site and three fifteen-site high-nullity systems were also assessed projectively in the homogeneous chart: multiplying every correction by a nonzero F5 scalar simply permutes the five code slots within each bank. None of these remaining systems has even one assignment with at most K codes. Their full scalar multiplicities are included in the table.

Replay each row with `node small-single-grade.mjs 11`, replacing 11 by the desired cardinality. The script performs the full nonzero-vector enumeration. The reference JSON files preserve the exact full counts. This completes the ordinary field proof with finite computation, independently of the pending Lean certification of the assembled field statement.
