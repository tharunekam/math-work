# Excluding the five-maximum, eleven-light endpoint histogram

For a weight-twelve pivot in the regular ternary ambient model, nonpivot weight counts (11,1,21,5) at weights (1,2,3,4) cannot occur. This removes one of the four remaining nontrivial histograms at square sum 284. The [five exact endpoint class witnesses](../weight-284-class-duals.json) precede this test. Throughout the proof, a light means weight one and a maximum means weight four.

## The maximum-pair hosts

There are 38 positive nonpivot marks. Every maximum has twelve distinct quadrangle hosts, supplying three other positive marks each, once each. Thus each maximum misses exactly one of its 37 potential neighbours. Let m count pairs of maxima that miss each other, x the number of missed maximum-light incidences, and t,q the number of three-maximum and four-maximum hosts. The five maximum degrees give x≤5−2m.

A light is in three hosts. If it misses d of the five maxima it needs at least 2−d extra maximum occurrences beyond at most one per host. A host containing k≥2 maxima can supply at most (4−k)(k−1) extras. Relative to 2·binomial(k,2), the loss is four for k=3 and twelve for k=4. The ten possible maximum pairs occur at most once, m of them zero times. Summing over eleven lights gives 22−x≤2(10−m)−4t−12q. Hence 4m+4t+12q≤3: all ten pairs occur on distinct two-maximum hosts.

Treat these ten hosts as the two-subsets of the five maxima. If a light belongs to two of them, they are disjoint pairs; three such hosts would use six distinct maxima. No two lights can belong to the same two hosts. Thus the lights lying in two of the ten select distinct edges of the Petersen graph. At most two selected edges use any vertex. Other lights occur in one or zero pair-hosts. A singleton on the pair (i,j) must miss at least one of the three other maxima. A light lying in zero pair-hosts misses at least two. The assigned misses use distinct maxima across different lights.

The enumeration chooses the Petersen edges, the number of singleton lights at each vertex, and the number absent, retaining all cases with a disjoint assignment of these necessary misses. Up to permutations of the five maxima there are 1,633 layouts. The all-light hosts in a layout each give one four-term linear dependency on the five maxima and eleven lights. Dropping all other host equations is a relaxation. Two such collections are equivalent if a permutation of maxima maps their host set onto the other and preserves which disjoint host pairs share a light. This yields 220 different collections: 105 have seven equations, 81 have eight, 29 have nine, and five have ten.

## The signed linear algebra

There are 17 signs, the first sixteen positive and the unique weight-two point negative. Counting an arbitrary hyperplane as in the [286 obstruction](../UNRESTRICTED-286-EXCLUSION.md) proves that the projective evaluation code C is totally isotropic for the diagonal form (1,…,1,−1) over F₃. Its dimension d is the rank of these seventeen columns. The ternary cap condition ensures that a nonzero evaluation word cannot have support below four: the signed dot identity converts that word into a dependency of the columns with the same support.

Rank below five cannot support seventeen cap points. To exclude rank five, project the sixteen positives from the negative point. Their projective directions are distinct. Let ℓ count their collinear triples. For hyperplanes containing the negative point the possible positive counts are 1,4,7,10, by the signed weight congruence and the minimum word support. Their zeroth through third binomial moments in rank five are 40,208,480,560+3ℓ. The first and last bins have multiplicities (32−ℓ)/9 and (ℓ−32)/9, so ℓ=32. Normalizing a missing-negative functional to one at the negative gives 81 affine charts. Their possible sizes are 0,3,6,9,12 and their four moments are 81,432,1080,1680−3ℓ. At ℓ=32 the multiplicity at size zero exceeds the one at size twelve by 11/3, impossible for integers. Thus d≥6.

Each complete quadrangle has exactly one relation, with four nonzero coefficients. Choice of signs on labelled vectors and on the rows permits us to normalize every coefficient on a spanning forest of the row/column incidence graph to +1. All other coefficients are free signs. Across the 220 collections, this gives 433,920 sign assignments. Let E be the span of the resulting rows; all have support only in the positive coordinates. Under the signed bilinear form E lies in C⊥. Therefore the rank of its Gram matrix is at most dim(C⊥/C)=17−2d, at most five. Exactly 7,298 assignments attain that necessary bound.

For each surviving assignment, compute the nullspace W of the equations, restrict the signed form to W, and diagonalize it. Every admissible physical row space lies in a maximal totally isotropic subspace of W. We discard systems whose universal column images already violate the cap condition or whose largest isotropic dimension lies below six. Only 94 systems remain. Each maximal isotropic subspace is its radical plus a maximal isotropic subspace of the nondegenerate quotient. The latter are exhaustively enumerated as reduced row echelon bases, with all pairwise and diagonal dot products checked in F₃.

The resulting 97,540 maximal spaces divide as follows.

| First failed necessary condition | Count |
|---|---:|
| Zero or coincident signed columns | 86,656 |
| Three cap marks collinear | 10,860 |
| An ordinary point shared by two mandatory complete hosts | 24 |
| Remaining | 0 |

In a host quadrangle every point on a secant other than its two marked endpoints is ordinary. This follows from the global cap and the presence of precisely four short points on a host. A nonpivot ordinary point belongs to exactly one selected plane. Thus the last 24 cases are impossible. All three rejections persist under further linear quotient if the target quadrangles and cap survive. No model is lost by testing maximal isotropic extensions first.

The independent rank-seven check has one system and 280 isotropic spaces, all failing point distinctness or the cap condition. It is contained in the comprehensive rank-at-least-six tally.

## Reproduction

Run the supplied `replay.py` in a clean directory containing these research sources. The layout, sign, and projective tests are deterministic. Python 3 and NumPy prepare the restricted forms. A C++17 compiler handles finite sign and isotropic-subspace enumeration. The numerical receipt gives file hashes and all stage counts.
