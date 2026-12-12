# Periodic local-refill barrier, and a finite macroscopic countermodel

2026-12-12 UTC. Written mathematics, not Lean-checked. Scope: obstruction to inferring a local **cardinality gain** from near-unit triangles and the nonunit matching alone. This is not an obstruction to every diameter-shortening deformation and is not a counterexample to the universal Erdős 99 conjecture.

## 1. Exact periodic gain bound

Let Lambda be the unit triangular lattice with fundamental area c0 = sqrt(3)/2. Let s >= 1 and P0 = s Lambda. A finite local replacement supported in the closed ball B(c,R) removes a finite S subset P0 intersect B(c,R), inserts a finite one-separated Q subset B(c,R), and requires Q to be at distance >=1 from P0 minus S. Put g = |Q|-|S|. For any positive integer m with ms > 2R+1,
    
    g <= m^2 (s^2 - 1).                                    (1)

Proof. Repeat this same replacement at every translate by the sublattice m s Lambda. Distinct support balls are at distance >= ms-2R > 1, so the inserted sets do not conflict, and old points surviving all replacements were among the old points compatible with each individual replacement. The copies of S are disjoint and so are the copies of Q. Reduction modulo the period lattice is injective on S and on Q because their diameters are <=2R<ms. The periodic result has m^2 - |S| + |Q| centers per period parallelogram, of area m^2 s^2 c0. The classical planar equal-circle packing density bound of Thue (radius-1/2 disks) gives center density <=1/c0. Thus m^2+g <= m^2 s^2, proving (1). This invokes only the density upper bound, not a uniqueness theorem for equality.

In particular, with m = floor((2R+1)/s)+1, m^2(s^2-1)<1 excludes EVERY positive integer cardinality gain in the ball, with arbitrary insertion positions, not just a triangular lattice refill. The same argument applies if the original finite packing coincides with s Lambda in B(c,R+1), and all removals and insertions are in B(c,R): lattice points outside B(c,R+1) cannot conflict with any insertion, so the finite exchange extends to an infinite-lattice exchange.

For 1<=s<=1+8/D one has s^2-1 <= (16D+64)/D^2. Hence the exact sufficient no-gain condition in the dilated lattice is m^2 < D^2/(16D+64), the same reciprocal scale as the arithmetic denominator exclusion. For example, using m=floor(2R+1)+1 (valid since s>=1), the no-gain radius can grow on the order of sqrt(D). This is an obstruction to a proof relying only on a bounded-radius replacement from near-equilateral geometry.

## 2. Explicit finite configurations: macroscopic local saturation and matching density

For every integer L >=200 divisible by 8, set s=sqrt(1+1/L^2), e=(1,0), f=(1/2,sqrt(3)/2). Define
    
    A_L = { s(i e+j f) : 0<=i,j<=L-1 } union {(-2,0),(-3,0)}.

There are n=L^2+2 points. All distinct patch sites have squared distance s^2(a^2+ab+b^2)>=s^2>1. Every patch site has nonnegative x-coordinate and is at distance >=2 from the two extra sites. The extra pair is a unit edge. Thus A_L has minimum distance exactly 1 and has no exact unit equilateral triangle.

Let D=diam A_L. From the two opposite patch corners and the triangle inequality,
    
    s sqrt(3)(L-1) <= D <= s sqrt(3)(L-1)+3 < 2L.

For the final strict bound use sqrt(3)<7/4 and s<=1+1/(2L^2); the resulting rational bound is <2L for L>=200. In particular D>=160, n>=23801, and
    
    0<s-1=1/(L^2(s+1))<1/(2L^2)<8/D.

Consider only the central patch indices L/8<=i,j<=7L/8-1. Partition these into disjoint 2 by 2 index blocks, using the three vertices with offsets (0,0),(1,0),(0,1) in each block. There are exactly t=(3L/8)^2=9L^2/64 disjoint equilateral triangles of side s, so 14t>n and 19t>n. Choosing one edge from each gives a matching of the same size. Its squared distance (L^2+1)/L^2 is reduced, so any representation with positive integer denominator q has q>=L^2. But D^2/(16D+64)<D/16<L/8<L^2. Thus all these matching edges simultaneously satisfy the earlier arithmetic exclusion.

Every site p in the central patch has distance at least s sqrt(3)L/16 from the boundary of the rhombus conv(s Lambda patch). This follows by projecting onto the perpendiculars to its four sides: each index margin is >=L/8 and the inter-row distance is s sqrt(3)/2. Write R=L/16. Then R+1 < s sqrt(3)L/16 for L>=200. The finite packing coincides with s Lambda throughout B(p,R+1), since all lattice sites in the closed rhombus belong to the patch and the extra sites are outside it.

Choose m=L/8+2, a positive integer. Then ms>=m>2R+1 and m<L, so m^2(s^2-1)=m^2/L^2<1. By (1), **no replacement supported in B(p,R) can increase cardinality**, even with arbitrary real insertion coordinates and deletion choices. This holds at all vertices of all the displayed disjoint triangles. Since D<2L, R>D/32: the protected radius is a fixed positive fraction of the configuration diameter, not merely a fixed radius or sqrt(D) radius.

These configurations are explicitly NOT globally diameter-optimal. Replace the entire dilated patch by the undilated lattice patch, leaving the extra pair unchanged. The resulting set is one-separated with minimum distance 1 and unchanged cardinality. Every patch-patch distance strictly decreases, and every distance from a nonzero patch point to either extra point strictly decreases (its squared distance has the form a^2||v||^2+2ad v_x+d^2, strictly increasing in the scale a>0 when v!=0, v_x>=0, d=2 or 3). The only remaining distances are <=3<D. Consequently the new diameter is strictly smaller. This distinction is essential: the construction is a rigorous limitation on the **local gain extraction** strategy, not a counterexample to true optimality and not a triangle-free local minimum for diameter.

## 3. Implications for the matching-based approach

The known quantitative disjoint-triangle and arithmetic matching conclusions, even supplemented by mesoscopic or small macroscopic local cardinality saturation at every matched endpoint, do not alone force an exact unit triangle. A strategy that attempts to turn every such edge into a bounded-radius positive-gain exchange cannot be justified solely by these conclusions. It must exploit true global diameter optimality (e.g. eliminate coherent tiny dilations, or use actual boundary/core constraints) or establish a genuinely nonlocal simultaneous shortening. The companion PATCH-GAIN-BUDGET.md uses true optimality to bound how frequently local gains could occur; the present countermodel shows why local gain existence itself is the hard missing step.

Density theorem reference: Thue's planar circle packing bound, e.g. R. Connelly et al., "Packings of Equal Disks in a Square Torus", Discrete & Computational Geometry, https://pi.math.cornell.edu/~connelly/pdf/10.1007_s00454-016-9843-x.pdf (discussion preceding Theorem 4). Only the classical density bound is used.
