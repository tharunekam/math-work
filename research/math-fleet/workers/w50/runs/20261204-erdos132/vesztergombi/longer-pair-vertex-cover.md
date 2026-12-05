# Distance multiplicity after deleting a cover of the longer pairs

Let A be a finite subset of the Euclidean plane and d>0. Let T⊆A include both endpoints of every pair of length d. Within T, choose C⊆T meeting every pair of length strictly greater than d and put k=|C|. The cover need only hold in T. Write μ_Z(d) for the unordered d-pair count in Z. Then
```
μ_A(d) ≤ |T| + k² + μ_C(d) ≤ |T| + (3k²−k)/2.
```
This statement is a mathematical derivation. The separate LongerPairStar.lean source implements the sharp k=1 specialization and its two-layer consequence.

## Contacts with the nonisolated diameter sites

Put X=T∖C, so |x−y|≤d throughout X. Let P⊆X consist of the sites with at least one d-neighbor in X, and put I=X∖P. The d-edges within X equal those within P. The planar diameter-edge inequality gives μ_X(d)≤|P|, also for P empty.

Fix c∈C. At most two sites x∈P satisfy |c−x|=d. Given three such sites on the d-circle about c, the upstream circle ordering lemma chooses flanks x,z and middle b with the oriented determinants at (c,b,x) and (c,b,z) strictly on opposite sides. Since b∈P, there is w∈X with |w−b|=d. In particular w≠c. The upstream three_neighbor_gt inequality forces |w−x|>d or |w−z|>d. Both alternatives contradict the diameter restriction in X. Hence all C-to-P d-edges together number at most 2k.

## The isolated sites and the two-circle bound

For x∈I let t_x be the number of d-neighbors of x in C. The nonnegative integer inequality t_x≤1+binom(t_x,2) holds for all t_x. Summing binom(t_x,2) over x∈I counts triples consisting of x and an unordered pair {c,c'} of its distinct d-neighbors in C. For each {c,c'} the sites x lie on both radius-d circles around c and c', so there are at most two. The number of C-to-I d-edges is consequently at most |I|+2 binom(k,2).

Adding the four disjoint edge classes gives μ_A(d)=μ_X(d)+e(C,P)+e(C,I)+μ_C(d)≤|P|+2k+|I|+k(k−1)+μ_C(d)=|T|+k²+μ_C(d). The second displayed inequality uses μ_C(d)≤binom(k,2).

For k=1 all distance-d pairs occur at most |T|+1 times. Whenever the support T omits at least one point of A this certifies d is rare. In particular, if the diameter pairs share a site and there is a site below the first two onion layers, the second-largest realized length is rare. The diameter is also rare.

## Sharpness for a single deleted site at every cardinality

Let p=(−1,0), q=(1,0), a=(0,√3), b=(0,−√3), and d=2. Exactly five pairs have length d and only ab is longer. The point z=(0,√3−2) lies on the radius-two circle about a. It has distance 2√3−2<2 to b and squared distances 1+(√3−2)²=8−4√3<4 to p and q. Choose an open ball of radius less than 1 centered at z on which all three strict inequalities to b,p,q persist and which contains none of the four original sites. Its circle intersection with the circle about a contains arbitrarily many distinct points. Any two selected points in that ball have distance strictly less than 2. Each added point contributes exactly one length-two pair, to a, and no longer pair. Consequently for every n≥4 there are n distinct planar points with exactly n+1 pairs at the second distance and exactly one diameter pair.

For fixed k the general estimate is uniform in both n and the number of distinct longer lengths. The quadratic term comes from multiple incidences with pairs of exceptional centers. It is not a claim that a specific cover of small cardinality exists for every configuration.
