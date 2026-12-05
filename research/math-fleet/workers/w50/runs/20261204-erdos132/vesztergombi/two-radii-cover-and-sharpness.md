# Two popular distances after deleting a small cover

Let A be a finite set of n plane points. Delete C⊆A of size k to leave X of diameter at most d>0, and let D>d. Write μ_Y(r) for the number of unordered pairs in Y at distance r. The Lean theorem `two_radii_cover` gives

    μ_A(d)+μ_A(D) ≤ n + 3k + 4k(k−1) + μ_C(d)+μ_C(D).

Inside C the two colors are disjoint, so their combined multiplicity is at most k(k−1)/2. Consequently two lengths at or above the remaining diameter, each with multiplicity greater than n, imply

    2n+4 ≤ 6k+9k(k−1).

In particular, if 6k+9k(k−1)<2n+4, the total number of distinct realized lengths at or above d is at most one more than the total number of rare lengths of A. Apply the two-radius estimate to any two popular upper lengths, using the smaller of them as the cutoff.

The proof separates X into its sites P with an internal d-neighbor and the remaining sites J. The internal d-edges form a diameter graph with at most |P| edges, and there are no internal D-edges. For each c∈C the two radii d and D each meet P in at most two points. For the equal radius this is the standard three-neighbor circle inequality. For D>d use the strict chart inequality: with the middle radius-D point as the positive longitudinal axis, every d-neighbor has a positive longitudinal coordinate, so one of the two flanks must be farther away. Each site of J with t neighbors in C at either radius contributes at most 1+binom(t,2) incidences. Any two distinct centers have at most eight common such sites, by four assignments of radii and the two-circle intersection theorem. This totals at most |J|+8 binom(k,2) incidences. Summing all edge classes gives the displayed bound.

The special two-cover diameter estimate with sharper constants is given in the research note [Further restrictions on two-cover diameter graphs](https://erdosproblems.ai/wiki/research/erdos_132/two_cover_diameter).

## Sharp order of the cover size

For every integer k≥50 let c_i=(i,0), 1≤i≤k, let C be these centers, put d=100k², and set D=√(d²+45). For ordered i≠j put

    u_ij = (i+j)/2 − 45/(2(j−i)),
    x_ij = (u_ij, √(d²−(u_ij−i)²)).

The radicand is positive, since |u_ij−i|≤(k−1)/2+45/2≤k. Subtracting the two squared-distance equations gives |x_ij−c_i|=d and |x_ij−c_j|=D. Let X be the set of these upper intersections, and A=C∪X.

Every x∈X has horizontal coordinate between 1−k and 2k and vertical coordinate between d−1 and d, since 2d−1≥k². Thus X has positive heights, is disjoint from C, and has squared diameter at most 9k²+1<d². Distinct centers are also less than d apart. For any fixed x, at most two collinear centers are at either prescribed radius, so no x has more than four preimages among the k(k−1) ordered pairs. Consequently

    k(k−1)/4 ≤ |X| ≤ k(k−1),   n=k+|X|.

For each integer t from 10 to k−9 inclusive, take the two sites

    (t, √(d²−2²)),   (t, √(d²−6²)).

The first is at radius d from both centers t±2 and at radius D from both t±7 because 7²−2²=45. The second uses t±6 and t±9 because 9²−6²=45. All centers used lie in C. Both sites are upper intersections defining X. The 2(k−18) designated sites are distinct, and 2(k−18)>k.

At either radius each site in X has at least one center neighbor, and each designated site has two. It follows that μ_A(d) and μ_A(D) are both at least |X|+2(k−18)>|X|+k=n. The cover size k is Θ(√n), and the larger radius D need not be the diameter of A.

## Exact finite example

Running `python3 two_radii_sharpness.py 50` uses fractions for every horizontal coordinate and squared height. The two-cluster diameter bounds eliminate all within-cluster pairs at either radius, so only center-to-site incidences enter the exact multiplicities. The computation returns n=2266 with 50 centers, 2216 other sites, and 64 designated sites. The two squared distances are 62500000000 and 62500000045. Their multiplicities are respectively 2306 and 2288. Exactly 2126 noncenter points have contact degrees (1,1), 18 have (2,1), and 72 have (2,2).

The construction establishes the exponent for this cover statement. No restriction on the number of rare distances in these examples follows from the construction. The infinite family above has an elementary written proof. The included finite certificate uses exact rational arithmetic in Python.
