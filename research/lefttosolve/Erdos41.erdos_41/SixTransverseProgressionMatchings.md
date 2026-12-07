# Six transverse quadratic progression directions can each give a perfect matching of the same cubic B₃ row

There are arbitrarily large n-site ordinary integer B₃ rows A of diameter Θ(n³) and six symmetric palettes S₁,…,S₆ of nonzero actual integer differences with all of the following properties.

* Each Sᵢ has n elements, |Sᵢ+Sᵢ|=O(n), and lies in a bounded number of progressions of length O(n) with one associated stride Mᵢ=Θ(n²).
* The six absolute strides are different and pairwise have bounded greatest common divisor. For every i≠j one has |Sᵢ+Sⱼ|=Θ(n²).
* Joining actual sites when their difference belongs to Sᵢ gives a perfect matching of A. The six matchings have disjoint edges. Their union is six-regular, a disjoint union of 24-vertex copies of the Cayley graph of S₄ on its six transpositions.

Thus the single bounded-doubling palette theorem in *SmallDoublingGapMatchings.md* can hold exactly for six palettes on the same row while their union fails even an approximate matching conclusion at every vertex. This uses actual repeated-term B₃ sums of integers and genuine quadratic progression strides.

## A cubic row from three nonzero field evaluations

Let Q=3^(2s+1) with s≥1, q=Q−1, and fix a generator of the multiplicative group of F_Q. Mark the four projective points α₁=0, α₂=1, α₃=−1 and α₄=∞. For t∈F_Q outside F₃ let uᵢ(t) be the discrete logarithm of t−αᵢ in [0,q) for i≤3; put u₄(t)=0. Let B=32q and set
```
c₁=B²+1,   c₂=2B²+B,   c₃=4B²,   c₄=−c₁−c₂−c₃,
a(t)=c₁u₁(t)+c₂u₂(t)+c₃u₃(t).
```
There are n=Q−3 parameters. If two triples of sites have the same sum, reduction modulo B first recovers the sum of the three u₁ values. Division and reduction modulo B recover the u₂ sum. The high coefficient then recovers the u₃ sum. Multiplying in the field gives equal products of the three t−αᵢ at each of the three finite poles. Hence the two monic cubics with the three parameters as roots agree at three distinct field elements. Their difference has degree at most two; they coincide and the root multisets are identical, including repetitions. This also gives injectivity of the parameters, or just use u₁. All a(t) are O(Q³); the ordinary triple count gives the matching lower diameter.

## The six free involutions

PGL₂(F₃) acts faithfully on the four marked poles and has order 24, so every permutation arises. Let gᵢⱼ exchange αᵢ,αⱼ and fix the remaining two. No nonidentity member of PGL₂(F₃) fixes a parameter t: the fixed-point equation has degree at most two over F₃, whereas F_Q has odd extension degree and contains no quadratic extension of F₃. Thus the action on the parameters is free. For each transposition take Sᵢⱼ={a(gᵢⱼt)−a(t):t∈F_Q outside F₃}. This is a symmetric set of n different nonzero signed differences. Uniqueness follows from the Sidon consequence of B₃. Thus the actual graph it induces is exactly the involution matching. Distinct transpositions act differently at every parameter, and each orbit of the full group has 24 points. This proves the Cayley description.

## Actual integer progressions

Use homogeneous linear factors f₁(X,Y)=X, f₂=X−Y, f₃=X+Y, f₄=Y. For any of the transpositions choose a representing matrix g. Since g permutes their zero lines, fᵣ(g(X,Y))=κᵣ f_{π(r)}(X,Y) for nonzero fixed κᵣ. At the normalized point (t,1), obtaining the parameter gt divides all four factors by the same nonzero scalar. Therefore the integer differences of their logarithms satisfy, componentwise,
```
u(gt)−u(t) = (π−I)u(t) + const(g) − common(t)(1,1,1,1) + q z(t).
```
Choose logarithm representatives in [0,q). Every component of z(t) lies in a fixed finite integer interval independent of Q, since each term before reduction is a sum of a bounded number of integers in that interval. The common term drops out on taking the dot product with c because Σcᵣ=0. For a transposition, (π−I)u(t)=(uⱼ(t)−uᵢ(t))(eᵢ−eⱼ), with the scalar in (−q,q). Consequently every difference in Sᵢⱼ belongs to one of a uniformly bounded number of progressions of length 2q with stride Mᵢⱼ=|cᵢ−cⱼ|. This proves the required individual doubling bound.

The six positive strides are
```
B²+B−1, 3B²−1, 8B²+B+2, 2B²−B, 9B²+2B+1, 11B²+B+1 .
```
They are distinct at B≥32 and all are Θ(Q²). Their defining polynomials are pairwise coprime over the rationals: 2B²−B splits, and the other five are nonproportional irreducible quadratics, with discriminants 5,12,−63,−32,−43. By a rational polynomial Bézout identity and clearing denominators, the positive integer gcd at every B is uniformly bounded for each pair. In each palette choose one progression carrying Ω(n) of its n actual signed labels. Within two such progressions, equality of two mixed sums gives Mᵢ v=Mⱼ w with |v|,|w|<2q. The reduced strides are Θ(q²), forcing v=w=0 when q is sufficiently large. Hence the two dense pieces have Ω(n²) distinct sums, as claimed.

For just two involutions there is also a prime-field version: over any prime p≡3 modulo 4 use the parameters t outside 0,±1, and t↦−t, t↦1/t. These commuting involutions act freely as a Klein four group. Their two perfect matchings form disjoint four-cycles. With integer digit weights 1,B,B² the two strides are B²−B and B²+B+2, of greatest common divisor two for B divisible by four. The characteristic-three construction above gives all six directions at once.

## Literal multiples and arbitrary prescribed phases

One can remove the affine residue offsets at all six strides while retaining a fixed positive fraction of the vertices. In each 24-point orbit choose a center and its six transposition neighbors, treated as seven named sheets. Record the residue modulo its stride of each directed center-to-leaf difference. There are uniformly boundedly many six-tuples of these residues for each Q by the progression proof above. Choose a largest class of orbits with the same tuple r₁,…,r₆. The number of surviving centers is Ω(n) with an absolute implied constant. Let X be an upper bound for the original positive labels with X comparable to Q³, and translate the entire j-th leaf sheet by a constant Lⱼ congruent to −rⱼ modulo Mⱼ. The center sheet has zero translation. Make Lⱼ differ from 20X·4^(j−1) by at most Mⱼ. The leading multiples of 20X record exact leaf-sheet counts in every triple sum, because each count is at most three and the total discrepancy from all original terms and all rounding corrections is below 10X for large Q. Equality therefore recovers those six counts and the count from the center sheet. The constant translations cancel, leaving equality of ordinary triples in the original row. Thus the translated row is B₃ and still has cubic diameter. Every center has a genuine nonzero multiple of each of six pairwise transverse quadratic strides to its corresponding leaf. All have absolute quotient O(n) and 1/7 of the final sites are these centers.

More generally choose a fixed finite tree from the Cayley diagram on an orbit, use its distinct vertices as sheets, and allow any prescribed residue pₑ modulo the stride Mₑ on each oriented tree edge. Pigeonhole the original finitely many residue patterns for all the edges at once. Choose the sheet translations from the root outwards. Prescribe L_child−L_parent ≡ pₑ−rₑ modulo Mₑ; choose L_child near its own distinct base-four positional multiple of 20X. All congruences hold and the sheet counts again protect B₃. The constant in the diameter bound may depend on the fixed tree. In particular two transpositions sharing a marked pole generate S₃; their two-color graph on that subgroup is a six-cycle. Take its five-edge spanning path and target zero on every edge. Four of its six named sheets have a genuine neighbor at each of the two exact-zero strides. Hence the proportion simultaneously participating at both strides is at least 2/3 on these cubic rows.

There is a direct obstruction to closing that last six-cycle at zero phases. For comparable quadratic strides with bounded gcd, an alternating cycle of length at most six and quotient bounds O(n) would separate into a zero sum of at most three nonzero signed labels within each stride, since each reduced stride exceeds any such sum. For four-cycles this forces a repeated directed edge up to sign. For six-cycles the three same-color edges are distinct and disjoint, yet a three-label relation would require them to form a triangle by B₃. This explains the path choice.

The numerical validator *verify_six_transverse_matchings.mjs* constructs finite fields and logarithm tables, verifies the integer row, identifies each matching, and checks its period bounds, pairwise mixed sums, and orbit sizes. The counterexample concerns combining different moving short-difference palettes; it leaves the infinite positive-liminf question open.
