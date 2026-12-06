# Recovering each local B₃ interval from bounded positive differences

Let A be an ordinary B₃ subset of the integers, D its unlabelled set of positive differences, and d∈D. Its two endpoints are unique. The entire set of sites between those endpoints, including both of them, can be reconstructed **up to translation and reflection from D∩[1,d] alone**. This gives local recovery even when A is infinite and the interval is arbitrarily far from its least site. No anchor or global membership oracle is required.

For gap labels u,h, say that u is an end part of h if u=h or h−u also belongs to D. The Schur path characterization says that a decomposition x+y=h comes exactly from splitting the unique interval of length h at an interior vertex, in one of the two orders. Consequently an end part is precisely a prefix or suffix interval. An arbitrary gap interval of length u lies inside the interval of length d exactly when there exists w with u an end part of w and w an end part of d. For the direct implication first take the suffix starting at the left endpoint of the smaller interval, then its prefix ending at the right endpoint. Both tests refer exclusively to labels at most d. These statements and the following characterization of consecutive gaps are formalized in LocalGapIntervals.lean.

Write r_D(h) for the ordered number of solutions x+y=h in D. For endpoints a_i<a_j, indexed consecutively within the row,
$$
r_D(a_j-a_i)=2(j-i-1).
$$
Every intermediate site supplies two orders. The orders differ since a midpoint would repeat the same gap. Repetitions across different splitting sites would identify two different occurrences of one old gap, by comparing the unique intervals for their constituent lengths. In particular indecomposable labels are precisely the gaps across consecutive sites.

To reconstruct a given interval, collect its contained labels by the two end-part tests and keep those which are indecomposable. Join two such labels when their sum belongs to the contained labels. The graph is exactly a path: consecutive atomic intervals concatenate and every successful addition concatenates two old intervals. Its labelled path order, unique up to reversal, gives the successive vertex positions by partial sums. A one-edge interval consists of a single graph vertex. Since all quantities queried are at most d, two B₃ rows with the same truncated gap set through H realize identical local configurations, up to translation and reflection, for every gap d≤H.

In particular the maximum number of original sites in an interval of length H is 2+max_{d∈D,d≤H} r_D(d)/2 whenever any such pair exists. For a finite n-site B₃ row the histogram of r_D over the whole positive gap set takes value 2(k−1) exactly n−k times, k=1,…,n−1.

## A quantitative converse for an arbitrary finite Sidon input

For a finite Sidon row of n vertices, meaning every positive difference is unique, define T(D)=Σ_{d∈D}r_D(d). The excess above 2 binom(n,3) measures every ordinary three-sum collision with multiplicity. If u is an unordered triple of row entries with repetitions, let m(u) be its number of orderings (1, 3 or 6). Then
$$
3[T(D)-2\binom n3]=\sum_{u<v,\ \mathrm{sum}(u)=\mathrm{sum}(v)}m(u)m(v).
$$
The ordering u<v is any fixed total order on unordered triples. To verify this identity expand the constant coefficient of (n+Σ_{d∈D}(t^d+t^(−d)))³, the ordered number of equal-sum pairs of triples. It equals n³+6n|D|+6T(D) by sorting the zero and nonzero exponents. Separating off identical unordered triples gives Σᵤm(u)² plus twice the collision sum, with Σᵤm(u)²=6n³−9n²+4n and |D|=n(n−1)/2. Subtraction gives the formula. Thus just the single exact scalar T(D)=2 binom(n,3) certifies ordinary B₃ for a supplied Sidon row, including all multiplicities.

For arbitrary finite or infinite positive rows the additional Sidon assumption can instead be removed from the endpoint-labelled path test. If two equal positive gaps a→b and c→d start at different vertices, arrange a<c. The three arcs a→b, a→c, a→d satisfy an additive relation with a common start, violating the concatenation condition. This yields B₃ iff every Schur triple of gaps is a concatenating path, independently kernel-checked in GapPathOnly.lean.
