# Approximate lattice cages with boundary-local conflict costs and no triangulation hypothesis

2026-12-09 UTC. w57 generation 2, w57-erdos99-20261205. Ordinary mathematics, not Lean-checked or independently reviewed. Uses the exact-cage saturation theorem in SATURATED-DELAUNAY-CAGES.md and the sharp shielding lemma in SHORT-BOUNDARY-LATTICE-CAGES.md. This is an alternative to the bulk lattice expansion in ROBUST-ROUNDED-CAGES.md.

## 1. Two-sided interior stability

Let A be a finite one-separated planar set. Let P be a simple polygon with cyclic vertices p_i in A and all edges of length <= sqrt(3). Let Q be a simple polygon with corresponding vertices q_i on a UNIT triangular lattice Lambda, also with edges <= sqrt(3). Assume |p_i-q_i| <= eps < 1/2. Put U=A intersect int(P), V=Lambda intersect int(Q), I=|U|, L=|V|. No triangulation of P by original sites is assumed.

Every original site a other than a boundary vertex has distance >=1/2 from every boundary segment of P: if its orthogonal projection is inside the segment, the nearer endpoint is at horizontal distance <=sqrt(3)/2 from the projection, whereas its total distance to that endpoint is >=1. Pythagoras gives the asserted margin. For projections outside the segment the nearest endpoint is already at distance >=1. The identical argument applies to lattice sites other than the q_i and boundary segments of Q. Interpolate corresponding polygon vertices linearly. Every intermediate segment is within eps of its original segment on either polygon; thus the continuous closed curve homotopy avoids each a in U and each x in V, even if intermediate polygons self-intersect. Winding number invariance gives U subset int(Q) and V subset int(P). In fact original nonboundary sites have identical interior membership in P and Q, as do lattice nonvertices.

## 2. Exact saturation after removing local conflicts

Define the two sets of bad interior sites:
  B = {a in U : some i has |a-q_i|<1},
  C = {x in V : some i has |x-p_i|<1}.
Let b0=|B|, c0=|C|, U0=U minus B, V0=V minus C.

The set U0 union {q_i} is one-separated. The polygon Q is an exact unit-lattice-boundary cage for this auxiliary set. Hence SATURATED-DELAUNAY-CAGES gives an integer surplus S0=L-(I-b0)>=0, and
  S0 >= k + (1/(8 sqrt(3))) sum_{ab in E} (|a-b|^2-1),                 (1)
for ANY collection E of distinct pairs in U0 of lengths [1,21/20], with k the number of auxiliary saturation sites in that proof.

All of V0 is strictly inside P by Section 1, is one-separated, and is at distance >=1 from the actual original vertices p_i by definition. Sharp shielding shows that replacing U by V0 preserves one separation from EVERY exterior original site. No boundary vertices move. The integer change in cardinality is exactly
  S=|V0|-I = S0-b0-c0.
In particular
  S >= ceil(k + (1/(8 sqrt(3))) sum_{ab in E} (|a-b|^2-1)) - b0-c0.     (2)
There is no bulk scaling penalty and no original triangulation requirement. In the conflict-free case b0=c0=0, a single original strictly nonunit near edge within P suffices for a surplus, even if the polygon vertices themselves are not lattice sites.

## 3. Conflict localization and an independent triangle-free test

Assume eps<=1/20. A bad original site must be a near neighbor of a boundary vertex, since |a-p_i|<1+eps for a witnessing i. In particular every a in B has at least one original near edge to the actual boundary, with length in [1,21/20). A bad lattice site must be a UNIT neighbor of a q_i: |x-q_i|<1+eps<sqrt(3), and distinct sites of the triangular lattice have either distance 1 or distance >=sqrt(3). Thus the losses can be counted using only boundary contacts. Both sets have at most 6 times the number of boundary vertices: seven original near neighbors would include two with angular gap <=2pi/7. Project them radially onto the unit circle about the boundary vertex; each moves by at most eps. Their original distance is at most 2 sin(pi/7)+2eps <1, contradiction. Hence no seven such neighbors. For lattice neighbors the bound is immediate. Consequently b0+c0<=12 times the boundary-vertex count. More usefully, a matching of near edges deep inside the cage, not incident to these original bad sites, can be used in (1) without paying the boundary cost per edge.

The conflicts can be certified by squared slacks without any lattice expansion: with d_i=p_i-q_i,
  |a-q_i|^2=|a-p_i|^2+2 d_i dot (a-p_i)+|d_i|^2,
  |x-p_i|^2=|x-q_i|^2-2 d_i dot (x-q_i)+|d_i|^2.
Testing these inequalities only at the indicated local neighbors suffices. Opposite signs occur in the two tests; a one-sided outward displacement alone does not certify the auxiliary original sites.

Independently, suppose A has no exact unit triangle and I-b0>6b, where b is the number of boundary vertices. Then S0>=1 even without selecting E. Indeed if S0=0, exact-cage rigidity implies U0=V. For a lattice point x in V at distance >1 from the boundary of Q all six unit neighbors lie strictly inside Q, giving a unit triangle among U0, contrary to the hypothesis on A. Every x in V is therefore within 1 of the boundary. Choose a closest boundary segment. If the closest point is an endpoint, x is a unit neighbor of that endpoint; otherwise choose the nearer endpoint of the segment, whose squared distance from x is <=1+3/4<3. Since x and that endpoint are distinct lattice points, their distance is again 1. Hence every x in V is a unit neighbor of a boundary vertex, and |V|<=6b, a contradiction. This establishes the stated integer obstruction with no original triangulation and without treating the artificial q_i as original sites.

## 4. Genuine global comparison

For an original diameter optimizer A of diameter D>1, let tau be the minimum vertex cover size of its original diameter graph. Given pairwise interior-disjoint cages satisfying the hypotheses of Section 1, replace only cages with positive S. Each new site is interior to conv(A). All replacements mutually preserve one separation: for a new site in another cage, its compatibility with each retained boundary vertex follows from the single-cage shielding result, and then shielding across the present cage applies. Original diameter endpoints are never removed by these interior replacements and new sites cannot be diameter endpoints. If the sum of positive integer surpluses is >=tau, remove a minimum original diameter cover and choose n sites of the remainder; their diameter is strictly smaller. Rescale if necessary to get minimum distance exactly one. Therefore the sum of positive surpluses is <=tau-1. In particular the sum of positive parts of the integer lower bounds (2) is <=tau-1.

This is a conditional comparison for the ORIGINAL optimizer, not a claim of an original unit triangle from a rounded replacement. A small approximation eps alone does not force b0 or c0 to vanish: arbitrarily small displacements can break exact boundary contacts. Nor does a matching of many nonunit short edges give a quantitative positive lower bound for the sum of their squared excesses. The next concrete goal is to find cages with zero (or sufficiently few) two-sided conflicts, or exploit the signed local constraints above to choose a lattice phase. No unrestricted Erdős 99 proof or new kernel claim.

## 5. A finite sufficient test for a conflict-free lattice phase

Fix the rounded polygon Q and translate it and its lattice by a vector v, retaining the original P. Choose a radius rho>=0 with eps+rho<1/2, and require |v|<=rho. The two-sided membership argument then holds uniformly for this translated lattice. The original interior U and translated lattice interior V+v remain indexed by the same finite lists U,V. In the following constraints ignore any pair whose unshifted distance is >=1+rho, since it cannot conflict after this translation.

For each remaining pair a in U, q_i, put r=a-q_i. The sufficient linear inequality
  r dot v <= (|r|^2-1)/2
implies |a-(q_i+v)|^2>=1, since the expansion of the latter adds the nonnegative term |v|^2. For each remaining pair x in V, p_i, put r=x-p_i. The sufficient linear inequality
  -r dot v <= (|r|^2-1)/2
implies |(x+v)-p_i|^2>=1. Thus feasibility of these finitely many closed halfplanes intersected with the closed radius-rho disk certifies b0=c0=0, and Section 2 gives a genuine surplus if U contains a strictly nonunit near edge. One may use the inscribed square |v_x|,|v_y|<=rho/sqrt(2) for a purely linear feasibility test. Helly's theorem in the plane gives a certificate involving at most three of these halfplanes (including square sides) if this sufficient system is infeasible. Infeasibility of this conservative linear test is NOT a certificate of geometric infeasibility: the omitted nonnegative quadratic term may restore feasibility. This is a conditional, finite test for the desired two-sided phase choice, not a proof that the test is feasible in arbitrary optimizers.
