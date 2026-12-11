# Unique actual boundary blocker and cap-deficit stability

2026-12-11 UTC, w57 generation 3. Written mathematics, not independently reviewed or Lean-verified. Independent refinement of EXACT-CAP-UNIT-PATCH-EXCHANGE.md at c8db3c14aa4ab4b1ca1de859a7ee3a723d9190fe. All sites used in the boundary condition are original, not snapped lattice sites.

## 1. At most one actual blocker per side

Let a=(0,0), b=(1,0) be an original unit edge, with the exterior side below the line. Any outside original site x=(s,-h) that conflicts with an interior-side point p across this edge, in the sense of the previous note, must have
    0<s<1, delta<=h<1, h^2>=1-min(s^2,(1-s)^2), delta=sqrt(3)/2.
Here h<1 follows from |x-p|<1 and the opposite-half-plane condition. In fact the region of such possible x has diameter strictly less than one in the pairwise sense (its supremal diameter is one, attained only at excluded limiting endpoints). To see this, take two candidates with s1<=s2, d=s2-s1 in [0,1). Since 1-sqrt(1-u^2)<=u for u in [0,1], each height satisfies
    0<1-h_i<=min(s_i,1-s_i).
Also s1<=1-d and 1-s2<=1-d. Therefore |h1-h2|<=1-d. If 0<d<1,
    |x1-x2|^2 <= d^2+(1-d)^2 < 1.
If d=0, the height difference is strictly less than one since both heights lie in [delta,1). Thus no two distinct original one-separated sites belong to this region. This excludes multiple blockers even if the face or union under consideration is nonconvex.

For each boundary edge e of a unit-face union R, there is consequently at most one site in A minus R that can obstruct an insertion across e. If there is such a site, its entire unit-disk cap above the edge line has area
    c(h_e)= arccos(h_e)-h_e*sqrt(1-h_e^2).
Its horizontal projection lies in (0,1): separation from a and b gives sqrt(1-h_e^2)<=s_e<=1-sqrt(1-h_e^2). The cap is exactly the set of interior-side points conflicting with this site across e; restrict to R for actual insertions. Set h_e=1, c(h_e)=0 for edges without a candidate. The actual excluded area in the previous global exchange is bounded by sum_e c(h_e), not merely sigma P. No claim that different caps are disjoint is required.

## 2. Quantitative cap-deficit stability and strict exchange

On [delta,1], c is continuous, decreasing and convex, since c'(h)=-2 sqrt(1-h^2) and c''(h)=2h/sqrt(1-h^2) on the open interval. Write sigma=c(delta)=pi/6-sqrt(3)/4. The chord bound gives
    c(h) <= sigma*(1-h)/(1-delta).
Hence for a triangle-free original configuration (every candidate h_e>delta, since h=delta forces s=1/2 and the forbidden original triangle),
    sum_e c(h_e) <= sigma P - [sigma/(1-delta)]*sum_e (h_e-delta) < sigma P
whenever P>0. Even with no blockers, the formula is valid. The exchange area bound now reads
    area(R) <= delta*(|A intersect R|+tau-1) + sigma P
               - [sigma/(1-delta)]*sum_e (h_e-delta).
It follows directly from the same original-cardinality diameter-cover deletion and lattice averaging, without invoking the separate strict Fourier-discrepancy lemma. The surviving old coordinates remain unchanged. It is a genuine strict improvement in the necessary area budget, not a proof of a smaller diameter absent a violation.

Conversely put q=|s-1/2|<=1/2 and e=h^2-3/4>=0 for an actual candidate. Endpoint separation implies e>=q-q^2>=q/2. The squared distances from x to a,b are both at most
    1+e+q+q^2 <= 1+4e.
If the cap area is at least sigma-eta, the chord bound gives h-delta<=eta*(1-delta)/sigma. Since h+delta<=1+delta, e<=eta/(4 sigma). Therefore both original squared endpoint distances lie in [1,1+eta/sigma]. In particular a nearly maximal cap forces an original near-equilateral triangle of which the boundary edge is EXACTLY unit. The exact cap maximum forces an exact original unit triangle. If eta<sigma this implication cannot refer to an edge without a blocker. This is a boundary stability statement, not a positive lower bound on every nonzero cap deficit.

## 3. Macroscopic clean-grid implication

Using the exact rectangular cancellation from the previous note, any clean m by k patch with triangle-free original sites satisfies
    sum_cells (sin(pi/3+angle_excess)-delta)
      <= (pi/3)(m+k)+delta*tau
         - [sigma/(1-delta)]*sum_boundary (h_e-delta).
If the cap penalty is close to its maximal possible linear contribution, most boundary edges have unique original exterior blockers forming near-unit triangles with those edges (apply Markov's inequality to the nonnegative cap deficits). Conversely empty or highly separated boundary edges lower the replacement threshold proportionally. The result is independent of orientation, convexity, or a common lattice phase of the original grid. It does not show the threshold is exceeded for an arbitrary optimizer; the remaining obstruction is the possible arbitrarily small angular excess and the cost of deleting residual diametral pairs. The original positive-density nonunit matching is not excluded. Root open.
