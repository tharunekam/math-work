# Nonlinear cap deletion gives superlinear surplus at fixed loss two

2026-12-05 UTC, generation 11. An explicit infinite construction in the cubic binary extension, with a paper proof and exact finite checks. It is not a new Lean certificate, a root disproof, or a literature-priority claim.

## Main theorem

For every power of two s>=4 put q=s^3 and N=q^2-1. There is a simple C4-free graph H of order N with minimum degree at least q-2 and

    e(H)-qN/2 = (s-1)(s(s-1)^2/2-1) = (1/2+o(1)) q^(4/3).

This is superlinear, unlike the additive and translated additive deletion models of generations 6 and 9, or a nonlinear set confined to one proper symplectic subfield plane. It supplies a new lower bound for the genuine global constrained maximum at any fixed loss C>=2. It does not give a bounded-gap sequence of degrees or a conclusion at loss one.

## Host and cap construction

Let F=F_q and K=F_s. The host P consists of all nonzero affine vectors (a,b) in F^2, an absolute vertex for each F-linear one-dimensional ray (q+1 vertices), and a pole p0. In characteristic two, affine vectors are adjacent exactly when their determinant is 1. Each affine vertex is joined to its own absolute ray, and p0 is joined to all absolute rays. There are no other edges. The determinant is symmetric in characteristic two and vanishes on the diagonal, so this is simple. Each affine vertex has q affine neighbors and one absolute neighbor; p0 has degree q+1; absolute vertices have degree q. There are q^2+q+1 vertices.

For two independent affine vectors the two common-affine-neighbor determinant equations have exactly one solution and their absolute rays are different. For distinct proportional affine vectors the equations are inconsistent, and their one common neighbor is the absolute ray. For an affine vertex and a ray vertex a common affine neighbor, if present, is the unique solution of the determinant equation on that ray. Two distinct ray vertices have just p0 in common. A pair consisting of p0 and an affine vertex has just its ray in common; p0 and a ray vertex have no common neighbor. Thus all distinct pairs have at most one common neighbor, proving C4-freeness without using a projective embedding assumption.

The quotient V=F/K is a two-dimensional vector space over K. Choose a basis, and in its coordinates let T be the parabola {(t,t^2):t in K} with one arbitrary point omitted. Every affine line meets the full parabola in at most two points: a vertical line fixes t and a nonvertical line imposes a monic quadratic equation. Thus T is a cap of size s-1. Denote by S_T its inverse image in F. It has s(s-1) elements, one full K-coset for each cap point.

Delete the affine set

    B = {(0,b): b in K*}
        union {(a,a z): a in K*, z in S_T}.

Let R consist of its represented rays, i.e. the vertical ray and the slopes z in S_T. Then |R|=R0=s^2-s+1 and w=|B|=(s-1)R0. Delete the absolute vertices of all R and any R0 additional rays outside R, and delete p0. There are enough additional rays since q+1>=2R0. The deletion size is (s-1)R0+2R0+1=(s+1)(s^2-s+1)+1=q+2, so H=P-D has order q^2-1.

## Proof of bounded loss, with no additive assumption on B

Write [z] for the class of z in V. A retained nonzero affine vertex v=(a,b) has the following numbers of neighbors in B.

* If a=0, then b is outside K*. The determinant equation requires the first coordinate of its neighbor to be 1/b, outside K; hence there is no neighbor in B.
* If a is in K* and v is retained, then z=b/a is outside S_T. A potential neighbor with first coordinate x in K* must have slope z+1/(ax), in the same K-coset as z, so none of those neighbors is in B. There is exactly one vertical neighbor (0,1/a) in B.
* If a is outside K, there is no vertical neighbor in B because 1/a is outside K. The candidate slopes z+1/(ax), x in K*, have quotient classes [z]+x^(-1)[1/a]. The nonzero vector [1/a] ensures these are the distinct s-1 other points of an affine K-line through [z]. At most two belong to T by the cap property. If the ray of v is in R, then [z] belongs to T and at most one of the other points belongs to T.

So a retained affine vertex loses at most two B-neighbors and at most its own absolute vertex. Its new degree is at least q+1-3=q-2. A retained absolute vertex lies on no represented ray, so it loses p0 but no affine neighbors, and has degree q-1. This proves the stated minimum degree. Deletion preserves C4-freeness.

## Exact surplus, two counts

Every nonvertical point of B has exactly s-1 nonvertical neighbors in B, one for each first coordinate x in K*, because the required slope stays in its K-coset. It has one vertical neighbor, giving internal degree s. Every vertical point of B has exactly s(s-1) neighbors, since its unique allowable nonzero first coordinate is in K* and all slopes in S_T qualify. There are (s-1)s(s-1) nonvertical and s-1 vertical points. Consequently

The sum of nonvertical degrees is s^2(s-1)^2 and the sum of vertical degrees is s(s-1)^2, so

    2e(B)=s(s-1)^2(s+1)=s(s-1)(s^2-1).

Alternatively, count the edges between distinct K-coset components: no such nonvertical edges exist, because a determinant-one pair with both first coordinates in K* has slopes in the same coset. Each component on s(s-1) points is (s-1)-regular in nonvertical edges, so its edge count is s(s-1)^2/2; there are s-1 components. There are additionally (s-1)s(s-1) vertical-to-nonvertical edges. This gives the same 2e(B).

Let a0=2R0 be the number of deleted absolute vertices. The host degree sum is q(q+1)^2. The degree sum of D in P is (q+1)(w+1)+q a0; the edges internal to D number e(B)+w+a0 (one ray edge for every point of B, one pole edge for every deleted absolute). Substituting in e(H)=e(P)-sum_D deg_P+e(D), using w+a0+1=q+2, gives e(H)-qN/2=e(B)-w, which simplifies to the claimed formula. It is positive for s>=4 and asymptotic to s^4/2.

The degree-histogram check below independently sums degrees at all retained vertices rather than using the deletion edge formula.

## Relation to the global upper bound and loss-one barrier

At fixed loss 2 the earlier unrestricted weighted degree-rounding theorem gives an O(q^(3/2)) surplus upper bound: for q sufficiently large, take b=q, H=1, L=2, K<=6q-11 in its notation. If the mean exceeds q, (4) of that note gives (1+(q+1)epsilon)^2<=3K. Thus this new family narrows the genuine global constrained-maximizer exponent gap to [4/3,3/2] along the cubic binary orders. No irregularity assumption on a maximizer is used to obtain this upper bound. This comparison is not an improved upper bound.

There is a precise limitation at loss one for this particular affine set B. Suppose s>=8. Each external quotient point (u,v) of the full parabola lies on a secant of T. Indeed c=v+u^2 is nonzero, and a secant joining t1,t2 passes through (u,v) exactly when (u+t1)(u+t2)=c. The map x->c/x on K* has exactly one fixed point, since squaring is bijective, giving (s-2)/2 distinct unordered pairs. Omitting one parabola point removes at most one pair; at least (s-4)/2 remain. The omitted parabola point itself is on no secant of T, by the cap property.

Any extra deleted absolute ray z outside R with [z] external to the full parabola therefore has a retained affine vertex losing two B-neighbors: choose a representative h outside K of a nonzero direction of a secant through [z], let a=1/h and b=az. The two cap points are distinct from [z] and correspond to distinct x in K*. Since a is outside K the vertex is retained, and the deleted ray then costs a third edge. Hence such a ray is forbidden at loss one. Only the s slopes over the omitted parabola point are safe additional rays. But R0=s^2-s+1>s, so the required number of extra absolute deletions cannot all be safe. This rules out loss one for the exact construction, not for arbitrary nonlinear sets.

At s=4 the secant argument has no positive lower bound after one omission and the exact search finds 28 safe additional rays, enough for the 13 required; one may then choose safe extras and get a loss-one witness at q=64. This is a finite exception, not an infinite loss-one family.

## Reproducibility and root scope

experiments/check_cap_deletion.py enumerates the affine incidences from B and independently computes all retained degrees for s=4,8,16 (q=64,512,4096). It checks the field multiplicative cycle, subfield, quotient basis, cap triple determinants, exact internal degrees, every retained vertex's minimum degree, the represented-ray loss improvement, the safe extra ray count, exact order, and edge surplus. The proof of C4-freeness is the host argument above, not an exhaustive enumeration of 4-cycles at q=4096. The script and output are pinned by the independent verification receipt. No Lean helper was changed; the prior 73 kernel checks remain intact. Local Lean and independent agent review are unavailable in this execution environment.

This advances the global construction side: fixed minimum-degree loss 2 does not limit nonlinear polarity deletions to linear surplus. It avoids the earlier single-subfield or additive hypotheses by using a cap of subfield cosets. It leaves the all-orders quantifier open: q=s^3 with s a power of two is sparse; independently chosen graphs at intervening orders are still required. It also does not establish unrestricted optimality, the loss-one asymptotic lower bound, or external literature novelty.
