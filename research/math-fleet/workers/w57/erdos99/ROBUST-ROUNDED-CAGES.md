# Robust rounded lattice cages with explicit boundary-error costs

2026-12-09 UTC. w57 generation 2. Written mathematics; no Lean compilation or independent review. Independent approximate-boundary variant of SATURATED-DELAUNAY-CAGES.md. The original optimizer is not moved; only interior sites are replaced under explicit conditions.

## 1. Interior stability and shielding

Let P be a simple polygon with cyclically ordered vertices p_1,...,p_b, all original sites of a one-separated set A, and boundary edge lengths <=sqrt(3). Let Q be a simple polygon with cyclically corresponding vertices q_1,...,q_b on a triangular lattice Lambda_s of nearest-neighbor spacing s>=1, each Q edge of length <=sqrt(3)*s. Suppose |p_i-q_i|<=epsilon, where 0<=epsilon<s/2. The lattice has fundamental cell area sqrt(3)*s^2/2.

Every lattice site x not a vertex of Q is at distance >=s/2 from the boundary of Q. In fact a lattice point not on the supporting line of an edge q_i q_{i+1} has distance from that line equal to the absolute determinant of two lattice displacements divided by the edge length, at least (sqrt(3)*s^2/2)/(sqrt(3)*s)=s/2. A collinear lattice point not an endpoint cannot lie in the segment (length <2s), and its distance to the segment is at least s. For each edge use the linear interpolation of both endpoints from Q to P. Every intermediate point of that edge is within epsilon of the corresponding original Q edge. The interpolated closed polygonal curve thus avoids each such x, even if an intermediate curve is not simple. Winding number invariance shows that interior lattice sites of Q remain strictly interior to P, and exterior lattice sites remain exterior. This argument uses no convexity or combinatorial stability of the intermediate curves.

If s>=1+epsilon, every lattice site x strictly inside Q satisfies
  |x-p_i| >= |x-q_i|-|p_i-q_i| >= s-epsilon >=1.
Consequently by the sharp sqrt(3) shielding lemma, replacing the old interior of P by all lattice sites strictly inside Q preserves separation from ALL exterior original sites; separation among replacement sites follows from lattice spacing. No boundary site is moved. Let I be the original interior count and J the number of these replacement sites.

There is also an unscaled variant with s=1, where no bulk spacing penalty is needed. Suppose instead
  (p_i-q_i) dot (x-q_i) <= 0
for every i and every lattice site x strictly inside Q. Then
  |x-p_i|^2 = |x-q_i|^2 - 2(p_i-q_i) dot (x-q_i) + |p_i-q_i|^2 >=1.
The same replacement is feasible. In particular if Q is convex, it suffices that each displacement is in the outward normal cone of Q at q_i. This is an explicit one-sided boundary condition, not a consequence of closeness alone.

## 2. Quantitative integer surplus criterion

Assume additionally that A intersect P is exactly the vertex set of a straight-line disk triangulation of P whose edge lengths all lie in [1,sqrt(3)]. This triangulation hypothesis belongs to the robust approximate-boundary variant only; it was removed for exact boundaries in SATURATED-DELAUNAY-CAGES. Write a0=sqrt(3)/4 and
  E=sum_T (area(T)-a0)>=0,
where the sum ranges over its original triangles. The nonnegativity follows from the Heron trilinear identity of SHORT-BOUNDARY-LATTICE-CAGES. There are 2I+b-2 triangles. Pick's theorem on Lambda_s gives
  area(P)=a0(2I+b-2)+E,
  area(Q)=s^2*a0(2J+b-2).
Therefore, writing Delta=area(P)-area(Q),
  2s^2*a0*(J-I)=E-Delta-(s^2-1)*a0*(2I+b-2).            (1)

The signed shoelace formula gives a simple uniform error bound. Put d_i=p_i-q_i and L_Q=sum_i|q_{i+1}-q_i|. With cyclic indices the signed area difference is
  (1/2)*sum_i det(d_i,q_{i+1}-q_{i-1})
  +(1/2)*sum_i det(d_i,d_{i+1}).
Its absolute value is at most epsilon*L_Q+b*epsilon^2/2 by the triangle inequality. Taking absolute areas instead of signed areas cannot enlarge their difference. Thus
  Delta <= epsilon*L_Q+b*epsilon^2/2.
Using (1), the integer J-I satisfies
  J-I >= [E-epsilon*L_Q-b*epsilon^2/2
          -(s^2-1)*a0*(2I+b-2)]/(2s^2*a0).              (2)

Whenever the numerator is strictly positive, there is at least one genuine surplus interior site. More generally, the ceiling of the right hand side is a rigorous lower bound on the surplus. For s=1 and the one-sided displacement condition of section 1, the bulk penalty vanishes. In that case even a small strictly positive original area excess suffices whenever it beats the actual area loss Delta.

For a triangulation edge of length u in (1,21/20], the face identity gives an area excess at least (u^2-1)/32 per incident triangular face, since 3-u^2>=1. Thus each original interior triangulation edge of such length contributes (u^2-1)/16 to a lower bound on E; sums over distinct such edges are allowed (the identity sums all sides). This supplies an explicit sufficient condition for (2) in terms of original nonunit edges and measured boundary errors. It does not turn a lower bound on the number of nonunit edges alone into a positive quantitative lower bound on their length excess.

## 3. Global diameter consequence and limitation

For pairwise interior-disjoint robust cages satisfying the shielding hypotheses, all simultaneous replacements preserve separation, as in SATURATED-DELAUNAY-CAGES. For each use the integer surplus J-I (or keep the old interior if that surplus is negative). Every inserted site is strictly inside conv(A) and cannot be a diameter endpoint. For an original optimizer with minimum diameter-graph vertex cover tau, true fixed-cardinality optimality therefore implies that the sum of nonnegative integer surpluses is at most tau-1. In particular, the sum of the nonnegative parts of the ceilings in (2) is at most tau-1. If it reaches tau, deleting an original diameter cover yields at least n sites with strict diameter decrease, a genuine contradiction.

These are conditional exact inequalities, not a proof that arbitrary approximate triangular-lattice charts have the boundary and error properties. The previous near-perfect triangle packing provides many short edges but does not itself supply simple rounded boundary cages, outward normal displacements, or a bound on total error smaller than area excess. Neither an exact original triangle nor the unrestricted Erdős 99 root is claimed. This note gives a concrete quantitative target for approximate phase rounding instead of assuming exact lattice boundaries.
