# A convex-hull incidence bound and the Tutte-Berge wheel matching
Supporting w57 research; written mathematics, no new Lean replay or independent reviewer. Based on VORONOI-WHEEL-MATCHING.md at cf9df28ae3dd6da5535eccf49c6117e7ce8cc93c. This improves its wider-window matching, not the pinned 8/D result.

## 1. A geometric incidence lemma independent of optimality

Let A be any finite one-separated planar point set, let 1 <= L <= 101/100, and let H contain exactly the pairs at distance <= L. Let T be its set of triangular cycles. As proved in the earlier note, H is straight-line plane, has degree at most six (disjoint radius-1/sqrt(3) Voronoi caps), and every triangular cycle is an empty triangular face. In particular, the angular interiors of triangles at a vertex are disjoint and there are at most six triangles incident to a vertex. These facts also follow directly from the separation lower bound and L<sqrt(2).

All angles of a triangle in T belong to [alpha,beta], where alpha=pi/3-1/12 and beta=pi/3+1/12. Indeed, the law of cosines and side bounds give (2-L^2)/(2 L^2) <= cos(theta) <= (2 L^2-1)/2, an interval contained in [0.48,0.521]. On [alpha,beta] sine is >=1/2, so cos(alpha)>=1/2+1/24 and cos(beta)<=1/2-1/24. Monotonicity proves the angle bounds.

Claim: For every C subset A of k>=2 vertices, the number F(C) of triangles of H with at least two vertices in C satisfies

    F(C) <= 3k-4.                                           (1)

For p in C let t_p count triangles incident to p having another vertex in C. Always t_p<=6. If C is noncollinear, take its h>=3 strict convex hull corners, ignoring collinear points along hull sides. At a corner p of interior angle theta_p, all directions from p toward other members of C lie in a closed wedge of width theta_p. Each triangle counted by t_p has at least one side ray in that wedge and angular width <=beta, so its angular interval is in the enlarged wedge of width theta_p+2 beta<2pi. The intervals have disjoint interiors, hence alpha t_p <= theta_p+2 beta. Summing over corners and using sum theta_p=(h-2)pi gives
    alpha sum_corner t_p <= (h-2)pi+2h beta.
Now (6h-7)alpha - [(h-2)pi+2h beta] = (h-1)pi/3-(8h-7)/12 > 0 for h>=3 (pi>3 suffices). Consequently sum_corner (6-t_p)>7, and by integrality this is at least eight. If C is collinear with k>=2, its two extreme points each have all other C sites on a single ray, so t_p alpha<=2 beta; since 2 beta<3 alpha, t_p<=2. These two extremes again contribute at least eight missing incidences. Thus in all cases sum_C t_p<=6k-8. Every triangle counted by F(C) contributes at least two to this sum, proving (1). For k=1 the correct bound is simply F(C)=0.

## 2. Maximum matching rather than greedy maximal matching

Let G be any spanning subgraph of H hitting every triangle of H by at least one edge. Write m for its maximum matching size. Tutte-Berge (e.g. https://cs.bme.hu/fcs/graphtheory.pdf, Theorem 3.10) supplies a subset S of vertices with

    m = |S| + sum_C floor(|C|/2),

where C runs over the components of G-S. This is the usual odd-component formula rearranged; no assumption that G is bipartite.

Every triangle either meets S, or contains an edge of G-S whose two endpoints lie in one component C. At most 6|S| triangles meet S. Charge the others to components using (1); overcount is harmless. Write o_* for the number of odd components of size >=3 and e_* for the number of even components (necessarily size >=2). Since 3k-4=6 floor(k/2)-1 for odd k, and =6 floor(k/2)-4 for even k, we obtain

    |T| + o_* + 4 e_* <= 6 m.                              (2)

Singleton components contribute zero. This inequality is a geometric strengthening of triangle-incidence counting. In particular |T|<=6m. It applies to arbitrary triangle-hitting edge labels, not only true nonunit lengths.

## 3. Original optimizer consequence

Use the preceding Voronoi-wheel result, which applies to every ORIGINAL globally minimum-diameter one-separated n-point configuration of diameter D, for 0<eps<=1/1200. In H with L=1+12eps there are at least 2(n-b) triangles, where b counts original sites with fewer than six neighbors within 1+eps, and b<=27(D+1/sqrt(3))/eps. No auxiliary inserted points appear. If the original configuration has no exact unit equilateral triangle, the strictly nonunit edges of H form a triangle-hitting graph G. Apply (2) to this actual original graph:

    m >= (n-b)/3 + (o_*+4 e_*)/6
      >= (n-27(D+1/sqrt(3))/eps)/3.                        (3)

For eps tending to zero and D eps tending to infinity this gives n/3-o(n) pairwise vertex-disjoint strictly nonunit edges with length 1+o(1), improving n/5-o(n) in the earlier note. For eps=1000/D, D>=1,200,000, its calculation gives b<n/6. Hence m>5n/18, in particular m>n/4. Each matching edge length is in (1,1+12000/D]. If its squared length is rational a/q in lowest terms then a-q>=1 and q>=D^2/(24000D+144000000). Thus an exact unit triangle must occur in any such optimizer if removing at most floor(n/4) exceptional original sites makes every remaining pair in the near window have rational squared distance with reduced denominator strictly below this threshold. The sharper floor(5n/18) exception allowance also follows. The original narrow-window 8/D theorem and its stronger denominator cutoff remain distinct.

## 4. Scope and limits

No equality of a near edge follows from this bound. The separator S and nontrivial components are for the actual nonunit graph, not a diameter cover or a coherent lattice patch. The new bound cannot be used as a shortening certificate without an additional argument linking those components to original optimality. Even arbitrary triangle-hitting labels on a triangular grid can have asymptotically n/3 maximum matching (mark only edges incident to one of the three vertex colors); these labels need not be realizable as Euclidean nonunit lengths. Thus a purely abstract triangle-hitting argument cannot in general improve the leading constant beyond 1/3. Root open. Next: leverage genuine length realizability and diameter-core constraints, rather than only hitting triangles. This is written research, not a submission.

## 5. Improved explicit constant in the same wide window

At D>=1,200,000 we have D+1/sqrt(3)<1.01D and n>=kappa D^2>0.8D^2. For eps=1000/D the exceptional bound is b<=0.02727D^2 < n/25. Thus (3) in fact yields m>8n/25, still with length <=1+12000/D. The exact-triangle arithmetic corollary can tolerate floor(8n/25) exceptional original sites. This improvement uses the same prior Voronoi bound and no additional optimality assumption; it does not improve the 8/D denominator cutoff.
