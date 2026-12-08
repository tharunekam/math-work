# Full F25 support at every cardinality from 25 through 63

At a conjugation-stable place over five with residue F25 and Frobenius conjugation, any normalized finite Euclidean configuration occupying all 25 digits and having **25≤n≤63** has at least two rare distances. No restriction on the digit multiplicities or on equilateral triangles is imposed. More generally, the sharper column of the table below gives sufficient minimum occupied support sizes for every indicated t=n−s. Any s up to 25 above its row's bound is covered.

| Extra sites | Minimum occupied support | Extra sites | Minimum occupied support |
|---:|---:|---:|---:|
| 8 | 5 | 24 | 16 |
| 9 | 6 | 25 | 16 |
| 10 | 6 | 26 | 17 |
| 11 | 7 | 27 | 18 |
| 12 | 8 | 28 | 18 |
| 13 | 8 | 29 | 19 |
| 14 | 9 | 30 | 20 |
| 15 | 10 | 31 | 20 |
| 16 | 10 | 32 | 21 |
| 17 | 11 | 33 | 22 |
| 18 | 12 | 34 | 22 |
| 19 | 12 | 35 | 23 |
| 20 | 13 | 36 | 24 |
| 21 | 14 | 37 | 24 |
| 22 | 14 | 38 | 25 |
| 23 | 15 |  |  |

## The diameter-matching alternative

For t≤4 see FOUR-EXTRA-ALL.md. For all 25 digits and t=5,6,7, every inner distance occurs at most n times: there are at most binom(t+1,2) inner pairs, and this is at most 28≤n. A counterexample with just one rare length would therefore consist of t marked diameter pairs and singleton representatives elsewhere, by the diameter-triangle obstruction. The full-plane theorem FULL-PLANE-DIAMETER-FOUR.md requires four true hues in some bank. Its total edge count is 75+6t+e_h(T), where e_h(T) counts norm-h edges among t marked digits. For t=5 and 6 even e_h(T)≤binom(t,2) leaves fewer than 4(n+1) edges. For t=7 each pair of h-circles with distinct centers in F25 intersects at most twice: subtract their equations to obtain a nonzero affine line, whose restriction of the anisotropic quadratic norm has nonzero quadratic coefficient. The common-neighbor bound on seven vertices gives e_h(T)≤14, so 75+42+14=131<4·33. At least one of the required four cross hues is rare.

For t≥8 the diameter-matching case is settled on every support. The unchanged geometric arguments in MATCHED-CYCLIC-ORDERS.md and MATCHED-ELEVEN-THROUGH-TWENTY-FIVE.md apply at t=8,9,10. The t=8 driver additionally checks the common first variation on all marked-to-occupied edges, as in FOUR-EXTRA-TWENTY.md. The final census and commands are in matched-joint-orders.json. If t>s a matching of t distinct digits is impossible.

## Nonmatching multiplicities

Start from the three tests of ARBITRARY-DIGIT-MULTIPLICITIES.md. Write m_i for the nontrivial digit sizes, E=Σ binom(m_i,2), and U=Σ u(m_i), where the sharpened computation uses the published exact small unit-distance maxima. Internal positive distances are disjoint from all cross distances at this stable place.

Vesztergombi's bound says that the second-largest distance of an arbitrary m-point planar set occurs at most floor(3m/2) times. The largest occurs at most m times. Every digit of size m≥4 has two distinct distances, so if floor(3m/2)+U−u(m)≤n, both its largest and second-largest are globally rare. The two largest **internal** distances across the entire configuration also both occur at most Σ_i min(u(m_i),floor(3m_i/2)) times: at any digit, whichever of these appears must be one of its two largest locally realized distances. [Vesztergombi, On large distances in planar sets](https://doi.org/10.1016/0012-365X(87)90027-6)

Let k denote the number of different internal hues under a hypothetical unique rare distance. It lies between the few-distance lower bound for the largest digit and 1+floor((E−1)/(n+1)). The second-largest internal hue, if it exists, must be abundant, since the global diameter is always rare. For k=2, any five-site digit is a regular pentagon, and either of its two lengths occurs exactly five times. For k=3, every seven-site digit is a regular heptagon or a regular hexagon with its center. The second-largest length has multiplicity at most seven and the largest occurs at least three times in either case. Both classifications are in Erdős–Fishburn, Theorem 1. These facts sharpen the per-digit maxima for the second-largest internal hue. [Maximum planar sets that determine k distances](https://doi.org/10.1016/0012-365X(95)00153-N)

The single internal hue allowed to be rare may always be taken to be the largest internal hue: if the diameter is cross-digit, in fact every internal hue must be abundant. In each digit of size m its contribution is at least binom(m,2)−(k−1)u(m), also at least one when the digit requires k distinct distances. The preceding pentagon and seven-point classifications improve this lower bound to five or three in the indicated cases. Reserve these copies before requiring at least (k−1)(n+1) edges for the remaining hues.

## Applying a local diameter cover

Consider any one digit C of size m≥2. Let k_C be its number of true lengths and A its number of local diameter endpoints. Erdős–Fishburn Lemma 1(b) gives a vertex cover of its diameter edges of size at most ceil(A/2). Removing that cover leaves at least m−ceil(A/2) sites determining at most k_C−1 distances. If g(j) is the maximum size of a planar set with at most j distances, then

m−ceil(A/2) ≤ g(k_C−1).

Use g(0),...,g(6)=1,3,5,7,9,12,13. For larger j, the same diameter-cover argument with A≤m yields the safe recursive bound g(j)≤2g(j−1)+1. [Erdős–Fishburn, Lemma 1](https://doi.org/10.1016/0012-365X(95)00153-N) and [Wei, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p38/pdf/).

The diameter of C occurs at most A times in C. If A+U−u(m)≤n it is globally rare, so every other length in C must be abundant. Otherwise at least k_C−2 of the non-diameter lengths in C must be abundant. Write p for the resulting lower bound, clipped at zero. Each of these p hues has at most A edges among local diameter endpoints by the ordinary semicircle theorem; it therefore needs at least max(0,n+1−A) further edges per hue. With r=m−A there are at most rA+binom(r,2) edges touching a local nonendpoint in C, and the other digit classes can together contribute at most min(E−binom(m,2),p(U−u(m))) to those p hues. The necessary inequality is

p max(0,n+1−A) ≤ rA+binom(r,2)+min(E−binom(m,2),p(U−u(m))).

For each digit the checker tries every integer A from 2 to m and every k_C allowed by the lower diversity bound and global internal edge supply. Failure for a digit excludes that multiplicity profile. No geometric independence from the placements of the other digits is assumed.

Run `node inner-diameter-cover.mjs` for all ordinary partitions in the stated ranges. The *.json companion records both the elementary and sharp small unit-distance modes. Every nonmatching profile is excluded on the tabulated ranges. At t=39, s=25 these particular bounds retain a profile of thirteen four-site digits and twelve singletons. The computations here do not settle that profile. These are conventional proofs using published finite classifications, with a full Lean assembly still outstanding.
