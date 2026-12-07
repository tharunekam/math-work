# A contiguous ordinary four-difference interval from one complete Bose chart

For every sufficiently large odd prime power q there exists an integer B₃ row A of exactly q points in [0,2(q³−1)) such that

    [1,cq²] ∩ ℤ ⊂ 2A−2A,

for an absolute c>0. The row uses one integer representative of *every* site of a single complete cubic Bose–Chowla chart, after one unit multiplier and one rotation. Every integer lift of every such complete transformed chart misses q²+q+1 in its ordinary four-difference set. Thus q² is the sharp order of the longest initial band obtainable from a single chart. Shared summands are allowed in an ordinary four-difference. In particular the exceptional singleton classes cannot be covered by four distinct summands in this construction.

The finite-field input and the all-generic bounded-lift argument are from `BoseFourDifferenceIntervals.md` at c2bc1c139aed6346e33df393f0cf37c7f93095a1. That construction adds an auxiliary translated row to repair singleton and scalar classes and reach length q^(3−ε). The argument here keeps the q original vertices alone, and the first scalar gap then imposes the order-q² ceiling.

## Short singleton edges under a random unit

Let v=q³−1, R=q²+q+1, and B the complete q-element Bose B₃ set modulo v. Its q(q−1) directed nonzero singleton differences are all distinct residues. Choose a uniformly random unit u mod v. If e has gcd g with v, then ue is uniform on the residues with this same gcd. For L=⌊c q²⌋,

    Pr(ue∈[1,L]) = #{n≤L/g:gcd(n,v/g)=1}/φ(v/g).

An inclusion-exclusion count gives L/v+O(2^ω(v/g)/φ(v/g)). For g≤√v this is L/v+v^(−1/2+o(1)), uniformly in v and g. For g>√v the total number of directed differences in all such classes is at most Σ_{g|v,g>√v} v/g≤v^(1/2+o(1)), using their distinctness, and the displayed probability is at most (L/v)·v^o(1) by bounding its numerator by L/g. These estimates use the elementary divisor bound τ(v)=v^o(1) and v/φ(v)=v^o(1). The expected total number of singleton edges in [1,L] is at most Lq(q−1)/v+q^(1/2+o(1)). Fix u with this upper bound. Freeze every endpoint of those edges, at most 2cq+o(q) vertices.

Rotate uB by cutting the circle inside its largest gap, with all representatives in [0,v). Its gap length is at least v/q>L for small fixed c. Every old directed singleton gap d∈[1,L] is consequently the actual positive difference of its two frozen representatives. It gives an ordinary four-difference by adding the same old site to each side.

## Simultaneous exact repair of every other label

The scalar subgroup has exponent-index set Rℤ/v. Unit multiplication preserves it, so no d∈[1,L] is a nonzero scalar. Outside the singleton classes, the finite-field lemma supplies ≥q/8 four-distinct split-quadratic witnesses for q sufficiently large, with each vertex occurring in at most two witnesses. Freezing the chosen sites eliminates at most 4cq+o(q) witnesses. Taking, for example, c=1/1000, greedy selection gives at least q/100 pairwise vertex-disjoint surviving witnesses. Indeed each witness meets at most four others.

Independently add either 0 or v with probability one half to each unfrozen representative. A given surviving unsigned pair-difference has its oriented physical value e in (−2v,2v), with e≡d mod v. Each of the possible corrections (d−e)/v∈{−2,−1,0,1,2} is attained by at least one of the sixteen choices of its four lift bits. For each d, its selected disjoint witnesses fail simultaneously with probability at most (15/16)^(q/100). A union bound over d≤L is less than one for all sufficiently large q. Since the modular row was B₃, every independent physical lift is an integer B₃ row.

Finally, equality of the residue value R with a modular four-difference would give P(θ)=λQ(θ) for split monic quadratics and λ∈F_q^* with λ≠1. The coefficient of θ² is different on the two sides, contradicting the degree-three basis. The assertion persists after every unit multiplier and rotation. All physical four-differences reduce modulo v, proving the ceiling.

The companion deterministic checker `verify_single_bose_band.js` constructs the full finite fields, tests every ordinary triple multiset, tests the four-difference band in ℤ, and checks the scalar hole. It is supplementary finite evidence. The asymptotic statement is proved above.
