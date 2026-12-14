# Boundary spoke monotonicity and a linear lattice-attachment defect

Written mathematics, support for w57-erdos99-20261205 generation 5. Not independently reviewed or Lean-verified. Uses the previously native-verified original diameter count (47478956837) for the optimizer consequence only. No periodic-core coherence assumption.

## 1. Original two-row monotonicity

Let A be a finite one-separated triangle-free planar set with nondegenerate convex hull. List ALL original boundary sites cyclically counterclockwise, including collinear subdivisions. Call a boundary site p_i good if both incident boundary segments have length exactly one and p_i has an original strictly interior neighbor q_i at distance one. For now the neighbors may be arbitrary original interior sites. Choose one at each good vertex. Write t_i for the unwrapped outgoing tangent angle of the boundary, with t_i-t_(i-1) in [0,pi), and write phi_i for the inward spoke direction using the lift inside the interior cone.

One-separation forces the angles between the spoke and the two boundary rays to be at least pi/3, and triangle-freeness makes both inequalities strict (equality gives a unit triangle of original sites). Thus
    t_i+pi/3 < phi_i < t_(i-1)+2*pi/3.
In particular a good vertex has exterior turn <pi/3. For consecutive good vertices i,i+1, both spoke directions relative to the COMMON edge tangent t_i lie in (pi/3,2*pi/3). Denote them by a,b. Their neighbors q_i,q_(i+1) are distinct: equality gives an original unit triangle using the common unit edge. In coordinates with p_i=(0,0), p_(i+1)=(1,0), their squared distance is
    |q_(i+1)-q_i|^2 = 1+2(cos b-cos a)+2(1-cos(b-a)).
If b>a and d=b-a, this equals
    1-4 sin((a+b)/2) sin(d/2)+4 sin(d/2)^2 < 1,
since 0<d<pi/3 and sin((a+b)/2)>=sqrt(3)/2>sin(d/2). This contradicts one-separation. Consequently phi_(i+1)<=phi_i, in the specified unwrapped lifts.

If b<a, the projection of the neighbor difference along the common edge is 1+cos b-cos a>1. If b=a, the two spokes are identical and the neighbor difference equals the common edge vector. Thus |q_(i+1)-q_i|=1 iff the two spoke vectors are identical. More quantitatively, with d=a-b>=0,
    1+(sqrt(3)/pi)d <= |q_(i+1)-q_i| <= 1+d.
The lower bound follows from cos b-cos a=2sin((a+b)/2)sin(d/2) and sin(d/2)>=d/pi; the upper bound is the triangle inequality and 2sin(d/2)<=d.

On a consecutive run of good vertices i,...,j, monotonicity and the endpoint inequalities give
    sum_(k=i)^(j-1) (phi_k-phi_(k+1)) = phi_i-phi_j
      < pi/3-(t_j-t_(i-1)).
In particular both the total spoke drop and total exterior turn on a good run are <pi/3, with their SUM <pi/3. A full boundary cannot be good: extending the lifts by one period would give phi_(i+m)=phi_i+2*pi but monotonicity requires phi_(i+m)<=phi_i. This holds for every choice of the inward neighbors. If there are B bad vertices, there are at most B good runs, and the total turn on good vertices is <B*pi/3 when there is a nonempty good run.

## 2. A linear defect bound from a discrete interior distance spectrum

More generally select a reference subset S of strictly interior original sites. Require q_i in S in the definition of good. Suppose the distinct distances between members of S are either 1 or at least 1+sigma, for sigma>0, and that the unit vectors between S sites use at most r unoriented directions. Let h be the number of strict hull vertices (equivalently the number of distinct oriented boundary segment directions). On each good run, every neighbor transition with nonunit length costs at least sigma in spoke drop by the upper bound in section 1. There are at most L=ceil(pi/(3*sigma))-1 such transitions per run (strict total drop <pi/3). For each remaining transition the neighbor difference equals the boundary unit edge vector, so its direction is one of at most 2r directed directions. There are at most 2B boundary edges incident to bad vertices and at most LB exceptional good-good edges. Counting distinct directions, not all boundary segments, proves
    h <= 2r+(2+L) B.
This bound needs no lower bound on the exterior turn at an individual strict vertex and allows arbitrarily many collinear subdivisions.

For S contained in one translate of an exact unit triangular lattice, its unit directions number at most 3 and its next possible distance is >=sqrt(3). Indeed the squared length of integer lattice coordinates is a^2+ab+b^2, a nonnegative integer congruent to (a-b)^2 mod 3, so it cannot be 2. Since 2(sqrt(3)-1)>pi/3, L=1. Hence
    B >= (h-6)/3.

## 3. Original global optimizer consequence

The earlier native-verified original diameter count gives k>=D distinct unoriented diameter directions for a triangle-free original global optimizer. The paired angular-gap result gives h>=k (each disjoint projective gap contains a boundary normal). Alternatively, every diameter endpoint is a strict exposed vertex and the planar diameter graph has at most h edges. Thus h>=D. These facts concern the original optimizer, not a translated or contact-minimal replacement.

Fix ANY translated or rotated exact unit triangular lattice and let S be its strictly interior ORIGINAL sites. Let m be the number of nonunit consecutive original boundary segments, and let u be the number of boundary sites without a unit neighbor in S. Every bad vertex is incident to a nonunit boundary segment or is counted in u; hence B<=2m+u. Consequently
    2m+u >= (D-6)/3.
In particular for D>6 either m >= (D-6)/12 or u >= (D-6)/6. If the original boundary is entirely unit-spaced, at least (D-6)/3 original boundary sites have NO unit contact into this chosen triangular-lattice subset, irrespective of its population. If all boundary sites have such an attachment, at least (D-6)/6 original boundary segments are nonunit. A cycle matching extracts at least floor(m/2) pairwise disjoint such segments.

This excludes a coherent exact triangular-lattice interior attached to an almost entirely unit-spaced original boundary at all but o(D) sites. It does not establish that arbitrary optimizers have those attachments.

## 4. Several grains and explicit transition cost

Partition or label the reference interior sites by finitely many translated/rotated exact triangular lattices. Choose one reference neighbor and its grain label at each good vertex. Let G count the boundary edges between consecutive good vertices whose chosen labels differ. Break each good run additionally at these G edges. There are at most B+G resulting subruns. Within each subrun the section 2 triangular-lattice distance gap applies, hence at most one nonunit neighbor transition. Across all grains let r be the number of distinct unoriented unit directions. The same count gives
    h <= 2r + 2B + G + (B+G) = 2r+3B+2G,
and for an original triangle-free optimizer D<=2r+3B+2G. If the number of grains is s, r<=3s. This supplies a necessary LINEAR grain-switch or missing-attachment budget whenever s=o(D). No assumption is made about distance spectra across different grains. The grain labels are choices, not physical alterations of the original set.

## Limits and integration

The exact monotonicity and spectral-gap lemma are independent of optimality. The linear-in-D bound uses actual global optimality through original diameter multiplicity. It gives a concrete boundary-core structure obstruction, stronger than requiring just a finite number of spoke defects. It does not prove a uniform positive length excess on the nonunit segments, nor that sites lacking an attachment can be moved inward while preserving separation, nor periodic coherence or existence of a triangular-lattice core. The bulk n/19 high-denominator matching does not imply any of these hypotheses. No unconditional exact triangle, native proof or upstream submission is claimed. Next: compare the forced missing attachments with true global refill budgets, or derive an approximate spectrum version with a controlled cumulative error.
