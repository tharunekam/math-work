# Joining unequal clique-free families

Let D(k,r) be one minus the Turán density of the complete r-uniform hypergraph on k vertices. Place an r-uniform family with no k-clique on m vertices and an r-uniform family with no l-clique on a disjoint set of n vertices. Take both families and add every r-edge meeting both sides. A clique on k+l−1 vertices would have at least k vertices in the first side or at least l in the second side. Its existence would contradict the choice of one of the two families.

Consequently the minimum number of missing triples, or more generally missing r-edges, on m+n vertices with forbidden clique size k+l−1 is at most the sum of the respective minima on m and n vertices. UnequalJoin.finite states this directly for the upstream extremal-number definition on Fin. The two forbidden clique sizes and the two vertex counts can be chosen independently.

Taking m/(m+n)→x and using the binomial asymptotics gives, for every x in [0,1],
    
    D(k+l−1,r) ≤ D(k,r) x^r + D(l,r)(1−x)^r.

For r≥2, the minimum of the right side is (D(k,r)^(−1/(r−1))+D(l,r)^(−1/(r−1)))^(1−r). The defects are positive by the elementary covering lower bound 1/choose(k,r). Differentiating shows the minimizing ratio x/(1−x) is (D(l,r)/D(k,r))^(1/(r−1)). Equivalently, the reciprocal (r−1)-st root of the defect is superadditive in the clique capacity k−1. For larger finite collections this iterates with arbitrary positive part proportions.

For r=4, use an empty part of clique capacity three (defect one) and the sign-matrix construction of clique capacity four (defect at most 5/16). The ratio 2:3 gives π(K₈⁴)≥9339/10000. Optimizing gives π(K₈⁴)≥1−(1+(16/5)^(1/3))^(−3). The rank-four input and the join argument produce lower bounds and leave the exact limiting value open. The finite Lean construction is supplied for the pinned Mathlib checker. The calculus argument here is separate.
