# Stability of the sharp bound on M concentric circles

Fix a positive integer M. A set of n distinct planar sites occupies exactly M positive radii about O, with n₀=0 or 1 according as its center is absent or present. Write h₁≥...≥h_M>0 for the ring populations, and let R count distances of unordered multiplicity from 1 through n.

Every such configuration satisfies R≥(M+1)n/4−O_M(1). This leading coefficient is attained asymptotically for every M. More strongly, if a sequence satisfies R≤(M+1)n/4+s with 0≤s=o(n), then for all sufficiently large n there are a single integer m, one rotation angle α, and signs of half-step offsets for the rings such that each layer is contained in an m-gon on its circle. All of the containing polygons have directions from α times the group of (2m)-th roots of unity. The total number of deleted vertices from the M containing m-gons is at most

    [4s + 352 binom(T,2) + 6M]/(M+1) + n₀,   where T=M(M+1)/2.

This bound is valid past the stability threshold. Its numerical constants after alignment come from the explicit 44-torsion-point comparison. In particular three rings with R≤n leave at most 1324 missing sites overall. With two rings and R≤3n/4+O(1), or with one ring and R≤n/2+O(1), the total number of missing sites stays bounded as n grows.

## The lower bound and its losses

For proving the lower bound we may assume R≤(M+1)n/4. For the stability claim the hypothesis similarly gives D≤R+n/2=O_M(n), where D is the number of distinct distances. The largest ring has at least (n−1)/M sites. The local rank and finite-rank unit-equation argument in the linked note therefore applies without any separate density assumption. That note uses D≤3n/2 at R≤n; for fixed M the only change is replacing 3/2 by a constant depending on M. In the estimate for the local angular rank, use r≤10(2D+1)M/(n−1). Every pair of genuinely different unordered radial types has O_M(1) common distances. All frequent distances must lie in at least two types or be incident to the center. [Angular comparison and degree proof](https://github.com/tharunekam/math-work/blob/1b571686f2aea4290797f5e14bdeefa7d09f8aa3/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/rare-distances-by-unordered-radius-pairs.md)

Using S_ij for the positive distance spectrum on one radial pair, including i=j, we obtain

    R ≥ Σ_{i≤j}|S_ij|−O_M(1).
    |S_ii| ≥ floor(h_i/2),       |S_ij| ≥ ceil(max(h_i,h_j)/2) for i≠j.

The second line follows from pinning and the bound of two target sites at one distance on a circle. Sorting the h_i and bounding the floors below gives

    R ≥ (M+1)(n−n₀)/4 + (1/4) Σ_{i<j}(h_i−h_j) − O_M(1).

Indeed each h_i has weight (M−i+1)/2 before the O(M) parity rounding. Its difference from the mean weight (M+1)/4 is (M+1−2i)/4, precisely its coefficient in the pair differences. This proves the lower bound. For the upper hypothesis with slack s, it also gives h_i=(n−n₀)/M+O_M(s+1). Every individual spectrum size exceeds the corresponding integer minimum by at most O_M(s+1), because the sum of all nonnegative excesses satisfies this upper bound.

## Recover the common polygons and their alignments

Let B_i be the h_i unit angular directions on layer i. Its quotient set H_i=B_i/B_i has size at most 2|S_ii|+1, and so |H_i|≤h_i+O_M(s+1)<3h_i/2 for large n.

Here is an elementary small-difference-set observation. If B is finite and nonempty in an abelian group and H=B−B satisfies |H|<3|B|/2, then H is a subgroup. For d=b−c, intersect B−b and B−c inside H. Their intersection has size at least 2|B|−|H|>|B|/2, which is the size of B∩(B+d). For d,e∈H both B∩(B+d) and B∩(B−e) contain more than half of B, hence meet. At a common site x both x−d and x+e belong to B, giving d+e∈H. The set H contains zero, is finite, and is closed under negation. In particular each H_i is a finite subgroup of the unit circle and B_i occupies all but O_M(s+1) sites of a coset of H_i.

For i≠j we have |B_i/B_j|≤2|S_ij|≤max(h_i,h_j)+O_M(s+1). If two elements b,b′∈B_j had b/b′∉H_i, then the translates B_i/b and B_i/b′ would lie in disjoint H_i-cosets, making |B_i/B_j|≥2h_i. This is impossible since s=o(n) and both populations are n/M+o(n). Therefore H_j⊆H_i. Interchanging i and j gives a single finite cyclic H=H_i, say of order m. For M=1 there is just this one H.

Choose α_i with B_i⊆α_i H. Each B_i occupies more than half of its H-coset. As a result B_i/B_j is the full coset (α_i/α_j)H: any translate of either normalized subset must intersect the other. If that coset is not inverse-invariant, then its inverse coset is disjoint from it. Each member has a different real part from all the others, because two unit complex numbers of equal real part are either equal or inverses. This would give |S_ij|=m in place of the required m/2+o(n). Hence (α_i/α_j)²∈H for every pair. Relative to α₁, all occupied and missing polygon directions are now (2m)-th roots of unity.

## Explicit holes after rigidity

All H_i and cross cosets are full for purposes of computing the spectra. Each internal spectrum has exactly floor(m/2) values, and each cross coset has at least ceil(m/2). The actual angular ratios of every full radial type consist of roots of unity. For different unordered radial types Beukers–Smyth's 22-times-Newton-area theorem gives at most 44 common lengths. Its infinite alternative is excluded by the constant and opposite-coefficient products as in the linked proof. Thus R≥Σ|S_ij|−88 binom(T,2)−M. Since Σ|S_ij|≥(M+1)Mm/4−M/2, rearrangement with n=Mm−missing+n₀ gives the stated bound. For M=3, Σ|S_ij|≥3m exactly: at odd m there are three (m−1)/2 inner and three (m+1)/2 cross counts; at even m each of the six counts is at least m/2. Consequently R≥3m−1323. With R≤n this gives missing≤1323+n₀≤1324. [Explicit torsion bound and its hypotheses](https://github.com/tharunekam/math-work/blob/45e0eb069dc39a7257fb736d82fcf31df8fe9bfd/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/angular-coset-density-and-rare-distances.md)

For sharp examples take an arbitrary odd order m=2v+1, M aligned regular m-gons and radii t^(3^i), i=0,...,M−1, with t>1 transcendental. All pair spectra are disjoint and all distances are rare. The exact count is Mv+binom(M,2)(v+1), with n=Mm. At M=2 this is floor(3n/4), and at M=3 it is n. [Full distinct-exponent proof](https://github.com/tharunekam/math-work/blob/5f56f6b1f6df761548f1f2b060ac1002be3837e2/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/three-quarter-power-circle-bootstrap.md)

This is a mathematical stability theorem using the cited finite-rank unit-equation, sumset and torsion-point bounds. The new small-doubling and alignment arguments are elementary.
