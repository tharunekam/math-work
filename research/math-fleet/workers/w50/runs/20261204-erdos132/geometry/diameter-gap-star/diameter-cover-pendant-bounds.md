# Unit-edge bounds from a cover of the diameter graph

Normalize the second-largest distance of A to one, and write n for its order and D>1 for its diameter. Let F be a vertex cover of its diameter graph, of size k, and put B=A without F. Let t count unit pairs inside F. Suppose W distinct sites outside F are known to have no unit edge in A. Then

    m₁(A) ≤ n+k+t+s·binom(k,2)−W,

where s=1 if every two sites of F are at distance at most √3, and s=2 without this condition. More precisely one can replace s·binom(k,2) with the sum of 1 over F-pairs at distance at most √3 and 2 over the other F-pairs.

Indeed B has pairwise distances at most 1. Let H be the sites participating in unit edges of B. The planar diameter bound gives m₁(B)≤|H|. Fix f∈F. Its unit neighbors in H lie on one short arc of the f-unit circle. The argument of all-ratios-three-leaf-star.md, with f as center, shows that only the two angular extremes can participate in unit edges in B. Thus F provides at most 2k unit incidences with H.

The remaining sites T=B without H include the W unit-isolated sites. For each other x∈T, its edges to F number at most 1+binom(deg_F(x),2). For two distinct F sites there are at most two possible common unit neighbors in T. If the distance between the F sites is at most √3, two such circle intersections have mutual distance at least 1. If it is greater than 1 this contradicts their membership in B; if equal to 1 both would belong to H. Thus at most one can lie in T in that case. The total contribution to the binomial correction is bounded by the stated sum. Adding t, |H|, 2k and |T|−W gives the claim. It applies even if there is no unit pair within B, with H empty.

There is a purely graph-theoretic lower bound on W. If a vertex v has b(v) pendant neighbors in the diameter graph, each of these sites is at distance D from v and is at distance at most 1 from every other site except v. The b(v) leaves lie on a short v-centered arc. Apply the same circle argument to any y≠v: at most the two angular extremes can have any unit edge at all. Thus at least (b(v)−2)₊ pendant neighbors are globally unit-isolated. Sets of pendant neighbors for different hubs are disjoint except for the uninteresting isolated two-vertex components. For a cover containing the hubs and no associated pendant sites, one may add these bounds.

For example, a double star with adjacent centers U,V has k=2 and t=0. If D≤√3 and (b(U)−2)₊+(b(V)−2)₊≥3, its unit distance is rare. A triangle with leaves attached to arbitrary corners has k=3,t=0, so the analogous sum ≥6 suffices. For D>√3 the existing arbitrary-configuration diameter-gap result also supplies the two-rare assertion; alternatively the direct count requires respectively one and three additional isolated sites in the two examples. These results allow arbitrary numbers of unrelated sites and impose no regularity conditions on the pendant arcs.
