# Radially admissible sites: a cover-sensitive exchange

Written mathematical lemma, w57 generation 3, 2026-12-10. Not Lean-checked or independently reviewed. This extends the candidate sparse-site exchange in outer/W57SparseSitesTwo.lean to sites with close or exact unit contacts, and uses the planar near-unit graph rather than requiring the candidate sites themselves to be two-separated.

## Proposition

Let A be any finite one-separated global diameter optimizer of diameter D>0, C a vertex cover of its diameter graph, c=|C|, and S=A minus C. Fix o in conv(A). For R>1 let F_R consist of original labels p in A satisfying a=|p-o|>=R and, with u=(p-o)/a,

    2 <u,p-x> <= |p-x|^2     for every x in S.

Then put T(p)=p-u. Every subset I of F_R whose distinct points have separation >= R/(R-1) supplies |I| distinct simultaneous replacement sites T(I), one-separated from S and each other, with all distances involving a replacement strictly less than D. Thus |I|<=c-1.

In particular if R/(R-1)<=sqrt(2), then

    |F_R| <= 4(c-1).

The last statement uses the classical four-color theorem. An elementary six-color variant gives |F_R|<=6(c-1), without that theorem. For example R=4 works. The condition involving x=p is vacuous, so F_R may include retained sites as well as removed sites. Neither a sparse-site hypothesis nor triangle-freeness is imposed.

## Proof

For p in F_R and x in S, the identity

    |T(p)-x|^2 = |p-x|^2 + 1 - 2 <u,p-x>

gives |T(p)-x|>=1. Thus the inserted point never coincides with a retained point. For x=p this is equality, so an eligible retained site actually gains a unit contact to its replacement. If x is at distance at least 2, the directional condition follows automatically by Cauchy-Schwarz, since 2 |p-x|<=|p-x|^2. Only close retained sites need checking.

For p=o+a u and q=o+b v with unit u,v and a,b>=R, the exact identities are

    |p-q|^2 = (a-b)^2 + ab |u-v|^2,
    |T(p)-T(q)|^2 = (a-b)^2 + (a-1)(b-1)|u-v|^2.

Since a-1 >= (1-1/R)a and similarly for b, the latter is at least (1-1/R)^2 times the former. Hence the stated separation on I guarantees separation of T(I). This is the same scalar mechanism as radial_half, with a general radius parameter.

The convex hull of A has diameter D: for arbitrary convex combinations, the distance is bounded by the corresponding weighted average of original distances. Moreover T(p)=(1-1/a)p+(1/a)o is a strict convex combination of two distinct points in this hull. For any z in the hull, strict convexity of the Euclidean norm ball gives |T(p)-z|<D (a>1, p!=o). In particular this applies to every x in S and every T(q), since T(q) is itself in the hull. All retained-retained distances are <D by the vertex-cover hypothesis. If |I|>=c, retaining S and adding c distinct members of T(I) gives a one-separated set of exactly |A| sites and strictly smaller diameter, contradicting global optimality. If the target requires minimum distance exactly one, scale down by the new minimum distance if it exceeds one. This does not increase diameter.

For the counting consequence, form a graph on F_R with edges whenever distance is strictly below s=R/(R-1)<=sqrt(2). Its straight-line drawing is planar. No vertex lies inside an edge, since the two subsegments would each have length at least 1, contradicting edge length <sqrt(2). Distinct edges without shared endpoints cannot cross: a proper crossing would produce a convex quadrilateral whose diagonals are these edges. At least one interior angle is >=90 degrees, and the law of cosines applied to its two adjacent sides (each >=1) forces the opposite diagonal to have length >=sqrt(2). This contradicts the strict edge threshold. Collinear overlaps are excluded by the same no-interior-vertex argument. Edges with shared endpoints meet only there. The four-color theorem now partitions F_R into four independent sets; each has size at most c-1 by the preceding exchange. The elementary six-color version follows by Euler's planar bound and greedy deletion of a vertex of degree <=5, also for every induced subgraph.

## Relation to the exact-triangle problem

In the previous sparse-site case all other original sites are at distance >=2, so all directional tests automatically pass, and the candidates themselves are two-separated; that special case has the sharper |F|<=c-1. Here exact unit contacts can remain, provided they lie in a safe angular sector: a retained unit neighbor x must satisfy <u,p-x><=1/2. For a retained near-unit neighbor the exact test is the displayed squared-distance inequality. This is an explicit global exchange obstruction on original labels, not an inference from a newly chosen minimizer to the original.

To use this toward Erdos99, one needs a diameter cover and an anchor with >4(c-1) admissible labels, or an independent set of size c in the eligibility graph. No such lower bound for arbitrary triangle-free optimizers has been established. In particular, free sites with extremely small positive slack need not be radially admissible for a displacement of one, and the verified positive-density almost-unit triangles do not guarantee eligibility. The unrestricted root remains open.
