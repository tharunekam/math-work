# Odd regular polygon with its center, orders five through thirty-five

For each odd integer q with 5 ≤ q ≤ 35, consider any finite configuration S in the Euclidean plane that contains an entire regular q-gon and its center. Both of the following statements hold.

* If S determines at most q+1 positive distances, every remaining site belongs to a single second rotational orbit b·R_q for a signed real scalar b, in coordinates where the initial polygon is the unit root set R_q. In particular |S| ≤ 2q+1. The maximum is attained by a regular 2q-gon and its center. Its chord spectrum has q lengths, and adding its center introduces at most one further length.
* For every total population from q+1 through 2q+4 inclusive, S has at least two distances each occurring on at most |S| unordered pairs. This includes arbitrary extra sites with no assumptions on their arithmetic or position.

These are exact finite theorems for sixteen specified polygon orders. The earlier 13-gon application is independently recorded at 3cac63c42a9eb7a8c59acc72187bc372d7e28eba. Previous W50 regular-ring results analyze other hypotheses, including unions of two complete regular polygons. Here the unrestricted extra sites, the center and the cap on the palette force the second orbit; its occupied subset may be arbitrary.

## Reconstruction off the axes

Write q=2m+1. The core has m+1 distances: m chord lengths and radius one. Their squared values stay distinct at the indicated splitting primes. Off the reflection axes a noncentral outsider has q different spokes to the circle. At most m+1 of them can be fresh; therefore at least m are old. Except in the direct small cases, the checker exhausts the split plane over the listed small prime. At every other residue site, at most m−1 old spokes occur. Three marked old spokes determine the observer by subtraction of squared distances; the three original and reduced anchors are noncollinear on their norm-one conics. A reduction landing on the center or original vertex agrees in its three assigned old distances with that site already in characteristic zero, so the original reconstruction equals it.

For q=9 a direct computation in the real cyclotomic field handles the 3,500 three-old-anchor assignments after rotating the first pin to angle zero. For q=5 it handles all 162 such assignments. With only two old circular spokes at q=5, the center spoke must be old or equal another circular spoke, else the three available new labels would be exceeded. Set X=x and V=2y sin(2π/q). For angle j let C_j=2cos(2πj/q) and U_j=sin(2πj/q)/sin(2π/q). The new equality is either 2X=1+L_center−L_0 or C_j X+U_j V=1. These linear equations together with the old spoke difference give 288 exact two-row reconstructions with nonzero determinant. For every candidate the original quadratic circle equation is checked, followed by actual equalities among all spokes. Both small-order tests leave no nonaxial outsider.

## One oriented representative

For odd q every nonzero point on a reflection axis has a unique rotation by a q-th root of unity taking it to the signed real axis. All points in its orbit have the same core-spoke palette. An oriented representative b has m+1 distinct angular squared spoke lengths b²−C_j b+1, and has the additional center spoke b². Either an angular spoke or the center spoke is old, or the latter equals an angular spoke. Thus b is a root of an explicitly enumerated monic quadratic or of C_j b=1. The program uses exact BigInt arithmetic in the real cyclotomic power basis for all characteristic-zero polynomial reductions. For each order it also specializes to a split prime and its quadratic extension for the finite palette comparison. Discriminants, common quadratic roots, linear coincidences, unit and zero roots are all checked against the original characteristic-zero equations, so two distinct original candidate parameters never merge. The linear denominators remain invertible. The finite tests may acquire additional distance coincidences, which can only relax the palette restrictions.

No two different noncore signed parameters have combined fresh spokes of size ≤m+1 at the recorded prime. This includes candidates whose individual spectra already use fewer than m+1 new lengths, notably when q is divisible by three. Thus all outsiders belong to a single signed orbit. Root-of-unity directions and all distinct sites in that orbit remain distinct at these primes.

## Uniformly many actual rare labels

For k occupied sites in the second orbit, each full-core or center spoke pattern gives an exactly determined contribution linear in k. Each internal squared chord type of the second q-gon has at most k occupied pairs: the corresponding fixed step on the cyclic indices defines at most one outgoing edge per occupied index, and q is odd so the opposite orientation is different. If 2k>q, each step actually occurs, by the intersection of two k-element subsets of a q-element set. For every reduced label the program sums the core count, the k identical full spoke rows and the upper bounds for the internal pairs. A mandatory residue label with total capacity ≤q+1+k supplies a genuinely realized rare distance over the reals; two different residue labels cannot count the same original distance. The last column gives the smallest guaranteed count for nonempty occupied subsets, across all candidate parameters and all k=1,…,q. With no outsider the original core itself has m+1 distances of multiplicity q. Summed across the sixteen orders, there are 115,269 parameter/population tests.

| q | Nonaxial prime | Radial prime | Signed radial candidates | Guaranteed rare, k>0 and at most q+1 labels |
|---:|---:|---:|---:|---:|
| 5 | exact | 10061 | 21 | 5 |
| 7 | 43 | 10039 | 36 | 7 |
| 9 | exact | 10009 | 50 | 7 |
| 11 | 67 | 10099 | 78 | 11 |
| 13 | 79 | 20021 | 105 | 13 |
| 15 | 61 | 12211 | 126 | 12 |
| 17 | 103 | 13669 | 171 | 17 |
| 19 | 191 | 15277 | 210 | 19 |
| 21 | 127 | 16843 | 236 | 19 |
| 23 | 139 | 18539 | 300 | 23 |
| 25 | 101 | 20051 | 351 | 25 |
| 27 | 109 | 22303 | 392 | 25 |
| 29 | 233 | 24419 | 465 | 29 |
| 31 | 311 | 25793 | 528 | 31 |
| 33 | 199 | 26863 | 578 | 31 |
| 35 | 211 | 28631 | 666 | 35 |

If S had at most one rare distance at any size N≤2q+3, the standard frequency budget would give D≤floor(N/2)≤q+1, reducing to the orbit result. At the boundary N=2q+4, D≤q+2. The case D=q+2 is saturated, with one singleton and all other multiplicities N+1, since N(N−1)/2=(D−1)(N+1)+1. Every old core length has multiple witnesses. Deleting an outside endpoint of the singleton leaves 2q+3 sites, still containing the core and using at most q+1 lengths, exceeding the proved capacity 2q+1. This proves the full size interval.

Run `node verify.mjs` to reproduce `receipt.json`. The source is standalone. The general unrestricted Erdős conjecture and a complete physical Lean translation remain separate obligations.
