# Joint cap deficit and Tutte--Berge denominator matching
2026-12-13. Supporting w57-erdos99-20261205, generation 5. Written mathematics, no new Lean replay or independent review. Based on the original-wheel proof cf9df28ae3dd6da5535eccf49c6117e7ce8cc93c, geometric incidence bound 80a030903df890bbe324ee2ddfadcbbc650bebe6, and full-wheel cap charge 8440fb75b09e55fbd79d1cc1d24cca3753ff39a6. New ingredients: charge the nongood vertices and the good-good edge excess to ONE joint deficit budget (not two copies of the budget); use maximum matching rather than a maximal matching's endpoint cover; and exploit that a good site's near edges are all in the narrower good-radius window.

## 1. Joint local-to-global budget
Let A be ANY one-separated n-site planar configuration, n>=3, diameter D. Write r=1/sqrt(3), a0=sqrt(3)/2, kappa=pi/(2 sqrt(3)). Let 0<eps<=1/1200, L=1+12eps<=1.01, H the graph of all original pairs with distance <=L. Call a vertex good if it has six other sites within 1+eps, and b the number not good. H is plane, has degree <=6, has only empty triangular cycles, and each good vertex is incident with six triangles (previous wheel proof). Thus any H-edge at a good endpoint is actually of length <=1+eps: the six near neighbors already exhaust the possible degree. No extra L<=1.001 assumption is needed for the cap derivative estimate.

For p in A, let V_p be the radius-r truncated Voronoi cell. By the disjoint-cap argument all deficits area(V_p)-a0 are nonnegative. At each nongood vertex the earlier proof gives a deficit >= c eps, c=pi sqrt(3)/81. At a good vertex there are exactly six nonzero caps: the full-wheel cap closure proof excludes any seventh neighbor within 2r. Its deficit equals the sum of six cap losses relative to unit distance. The derivative of each cap loss as a function of squared distance x is sqrt(4/3-x)/(4 sqrt(x)); for 1<=x<=(1001/1000)^2 this exceeds h=143/1000 (square both sides). The bound applies because 1+eps<1.001. Let S be the sum of squared-length excess over distinct unordered H-edges with both endpoints good. Summing over good endpoints charges each such edge twice, and does NOT spend the deficit of a nongood vertex. Consequently

    a0 n + c eps b + 2h S <= pi(D+2r)^2/4.             (1)

The right side is the isodiametric area bound on conv(A)+B(0,r), which contains the truncated cells. This simultaneous inequality is valid without optimality.

If A is an original global diameter optimizer, translated unit triangular-lattice disk averaging implies n>=kappa D^2 (indeed n>=1+kappa D^2). Subtract a0 n in (1):

    c eps b + 2h S <= pi r(D+r).                      (2)

The joint charge, rather than separate bounds on b and S, is critical below.

## 2. Hitting only the triangles that survive the low-denominator edge charge
Assume A has no exact unit equilateral triangle. Take a real cutoff Q>=1. Define G_Q on the original vertices to contain precisely H-edges with BOTH endpoints good whose squared length is irrational or rational with reduced positive denominator >Q. All its edges are strictly nonunit. Let m be its MAXIMUM matching cardinality.

There are at least 2n-6b triangles of H with all three vertices good: count the six good-center incidences per good vertex and discard at most 12b good incidences on triangles containing a nongood vertex. (Each nongood vertex is incident to at most six triangles; each such triangle has at most two good incidences per nongood incidence.)

Among these triangles, every one not hit by an edge of G_Q has a strictly nonunit edge with rational squared length a/q, q<=Q. Its excess (a-q)/q >= 1/Q. Such an edge has two good endpoints and contributes to S. There are at most Q S distinct eligible edges and each can occur in at most two triangles. At least 2n-6b-2QS all-good triangles are therefore hit by G_Q.

The geometric Tutte--Berge argument applies to ANY subfamily of triangles hit by a graph, not just all of H. To recall: for k>=2 vertices C the convex-hull angle incidence estimate F(C)<=3k-4 counts all H-triangles with at least two vertices in C. For k=1 the count is zero. For a Tutte--Berge minimizing separator X of G_Q, m=|X|+sum_C floor(|C|/2) over components of G_Q-X. At most 6|X| H-triangles meet X. Every remaining hit triangle has two vertices in some nonsingleton component C; it is counted by F(C)<=3k-4<=6 floor(k/2). Thus the number of hit triangles is <=6m, even if G_Q does not hit every H-triangle. Combining,

    3m >= n-3b-QS.                                    (3)

This uses actual squared lengths of the original sites, not lengths in a replacement.

## 3. Absorb all nongood vertices into the same budget
Suppose Q c eps >=6h. Multiplying (1) or (2)'s joint deficit by Q/(2h) then dominates BOTH terms 3b+QS in (3). For every triangle-free one-separated A (not necessarily optimal),

    n-3m <= (Q/(2h)) [pi(D+2r)^2/4 - a0 n].            (4)

For original optimizers,

    m/n >= (1 - (Q/(hD)) (1+r/D))/3.                  (5)

In particular, for fixed lambda>0 with Q=lambda D and eps=C/D, if lambda c C >=6h, the limiting lower bound on m/n is (1-lambda/h)/3. There is no separate O(1/C) nongood-site penalty. This is useful precisely because bad-wheel deficits and good-edge strain compete for the same finite area.

## 4. Explicit wider-window theorem
Take D>=240000 and eps=200/D. Then eps<=1/1200, L=1+2400/D. For every Q>=D/14, Q c eps >= (200/14)c >6h (use pi>3, sqrt(3)>17/10). With r<1, (5) gives the following strict comparisons, verified by rational arithmetic:
- Q=D/14: (1000/2002)(1+1/240000)<1/2, hence m>n/6.
- Q=D/10: (100/143)(1+1/240000)<7/10, hence m>n/10.
- Q=D/9: (1000/1287)(1+1/240000)<11/14, hence m>n/14.
- Q=3D/25: (120/143)(1+1/240000)<16/19, hence m>n/19.

These are separate maximum matchings for the indicated cutoff, not one matching claimed to have all four cardinalities. Each edge is in the narrower window (1,1+200/D], since both endpoints are good and its squared length is irrational or has reduced denominator strictly greater than the indicated Q. At each cutoff, deleting at most the floor of the stated matching lower bound in sites cannot remove every such edge. Thus each gives a conditional exact ORIGINAL triangle criterion in terms of an arithmetic exception-site budget. The narrow-window Lean 4.36 result with tolerance 8/D remains separate, and has a much smaller diameter cutoff.

## 5. True strict shortening from a small bad-arithmetic matching
Let A be any triangle-free one-separated n-site configuration with D>=240000. Define H, eps, and the good-good bad-arithmetic graph G_Q as in sections 2 and 4. If m(G_{D/10})<=n/12, then (4) yields

    n(a0 + (429/200)/D) <= pi(D+2r)^2/4.

Here 2h*10*(1-3/12)=429/200=2.145. Divide by a0; A0=(429/200)/a0>99/40=2.475, using sqrt(3)<1733/1000. Also 4r<231/100, using sqrt(3)>1732/1000. Set delta=3/40=0.075. Then

    (D-delta)^2(1+A0/D) - (D+2r)^2
    > (99/40 - 2delta - 231/100)D - 2delta*(99/40) - 4/3
    = (3/200)D - 297/800 - 4/3 >0.

For the lower bound expand (D-delta)^2(1+(99/40)/D), dropping positive constant and inverse-D terms. Consequently n<kappa(D-delta)^2. Translation averaging supplies at least n triangular-lattice sites in a disk of diameter D-delta. Choose n sites; if their minimum separation is greater than one, divide by it. The competitor has exactly n points, minimum separation exactly one, and diameter <=D-0.075. In particular an ORIGINAL optimizer cannot satisfy this bad-arithmetic matching hypothesis while triangle-free. No independent upper bound on b or assumption of small arithmetic-exception vertex cover is needed for the construction. The criterion is conditional: no theorem yet bounds m(G_{D/10}) from above for arbitrary original optimizers.

## 6. Scope
The new proof strengthens the previous written matching count, cutoff, and diameter/near-window requirements together. It does not prove the unrestricted exact triangle statement. Irrational and arbitrarily high-denominator small excesses remain possible; no derivation of their absence from the original rigid skeleton is known here. No new native Lean acceptance is claimed. The formal 8/D matching, original n/14 almost-unit triangles, and connected vector-preserving equivalence remain separate prior verification targets.
