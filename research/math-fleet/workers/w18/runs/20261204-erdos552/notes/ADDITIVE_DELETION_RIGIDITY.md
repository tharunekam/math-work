# Additive deletion rigidity and linear edge-surplus obstruction

2026-12-04 UTC, w18 generation 6. Paper theorem and exact finite checks, not a Lean certificate or a solution of the root. This closes a natural attempt to improve the generation-4 subfield deletion construction to superlinear surplus using arbitrary binary additive subspaces.

## 1. Statement and model

Let q>=4 be a power of two. Use the full binary polarity graph P of generation 4: its nonabsolute points are affine vectors (1,x,y), identified with F_q²; the affine zero is p0. Absolute points correspond to the q+1 directions L (one-dimensional F_q-subspaces). Two nonzero affine points u,v are adjacent iff det(u,v)=1. Each nonzero affine point has exactly one absolute neighbor, its own direction. The point p0 is adjacent to all absolute points and no affine points. Absolute points are pairwise nonadjacent. The full graph has q(q+1)²/2 edges, is C4-free, and degrees q (absolute) and q+1 (nonabsolute).

Consider an arbitrary binary additive subspace W of F_q², and delete precisely its nonzero vectors B=W minus {0}, a set A of absolute points, and optionally p0. Write w=|W|, b=w-1, a=|A|, t=1 if p0 is deleted and t=0 otherwise. Suppose the remaining induced graph H has N=q²-1 and minimum degree at least q-C for an arbitrary integer C>=1. Thus a+b+t=q+2. Since w is a power of two and w<=q+3<2q, we have w<=q.

**Theorem.** Every such H satisfies

    e(H)-qN/2 <= (C+1)q.

In particular, no sequence of binary additive deletion models with any fixed minimum-degree loss C can have superlinear edge surplus at this order. This is a restriction on a construction class, not on all feasible graphs.

There is a stronger exact classification for C=1: p0 must be deleted; either W is collinear (including zero), in which case the surplus is -b, or

    W = K u + K v,   K a subfield of F_q of order s,
    u,v F_q-linearly independent, det(u,v) in K*,
    w=s², q>=s²+s-1, q>=s³.

In the second case A contains every direction represented by W, and

    e(H)-qN/2 = (s-2)(s²-1)/2 < q/2.

Conversely these collinear and subfield choices satisfying the stated direction and cardinality conditions give feasible witnesses. Thus the previous generation-4 family realizes every possible positive-surplus value of this additive deletion model (up to the choice of basis, subfield, and absolute deletion set); larger additive dimensions do not evade its linear barrier.

## 2. Direction kernel and counting lemma

For each direction L choose a nonzero u in L and let r_L=|W intersect L|, including zero. For any nonzero v=lambda*u in L, the linear map x -> det(v,x) on the binary vector space W has kernel W intersect L, so it has either zero or r_L solutions of value 1. None of those solutions is zero or v. The set of nonzero lambda with such solutions has exactly w/r_L-1 elements: they are the inverses of the nonzero elements of det(u,W).

Thus the internal degree sum contributed by the points of B on L is at most r_L*(w/r_L-1)<=w, and also at most r_L*(r_L-1). These two bounds do not require any assumption of feasibility. Summing over the directions uses sum_L(r_L-1)=b.

Let b_A be the number of B points whose absolute direction belongs to A, and let e_B denote the number of internal edges of the affine graph on B. The deleted induced graph has exactly t*a+b_A+e_B edges, and its degree sum in P is (q+1)(q+2)-a. The exact surplus identity is therefore

    e(H)-qN/2=(1+t)a+b_A+e_B-2(q+1).                 (1)

For t=1 this is e_B+b_A-2b<=e_B, and for t=0 it is e_B+b_A-b-q<=e_B. We only need to bound e_B for the general theorem.

## 3. If p0 is retained

The remaining degree of p0 is q+1-a, so a<=C+1. Call a direction heavy if r_L>C+1. Every heavy direction must belong to A: a surviving absolute point on L has lost r_L-1>C neighbors otherwise. There are at most C+1 heavy directions. By the two counting bounds above,

    2e_B <= (C+1)b + (C+1)w <= 2(C+1)q.

This proves the claim in this case.

For C=1, a<=2 would imply b=q+2-a>=q, hence w>=q+1, contradicting w<=q. So p0 cannot be retained at this threshold.

## 4. If p0 is deleted: large directions force a subfield

Now call L heavy if r_L>C. A surviving absolute point on L loses p0 and the r_L-1 points of B in its direction, so every heavy direction must be in A. If an affine v outside W lies on a heavy L and has any B-neighbor, it loses r_L B-neighbors and its absolute neighbor, hence more than C+1 neighbors. This is impossible because its initial degree is q+1. Every eligible nonzero lambda from Section 2 must consequently correspond to a point in B. The size comparison gives

    w/r_L-1 <= r_L-1, or r_L²>=w.                 (2)

If there are at most C+1 heavy directions, Section 2 gives

    2e_B <= C*b+(C+1)*w <= (2C+1)q.

Suppose instead there are more than C+1 heavy directions. There are at least two distinct heavy directions L1,L2. Their intersections with W have trivial intersection, so the product of their sizes is at most w. By (2) each is at least sqrt(w), hence both sizes equal s=sqrt(w), and their direct sum equals W.

Choose nonzero u in W intersect L1 and v in W intersect L2. Express W=S u + T v for binary additive subspaces S,T of F_q, both of size s and containing 1. Each other direction is F_q*(u+c v), c nonzero; its intersection size with W is |S intersect c^-1 T|. By (2) such a direction is heavy iff this size equals s (since the size is at most s and s>C). Equivalently cS=T.

There is at least one such non-axis heavy direction, since the total number of heavy directions exceeds C+1>=2. Choose c0 with c0S=T. Define

    K={k in F_q: kS subset S}.

This is a subfield: it contains 0,1, is closed under addition and multiplication, and every nonzero element acts injectively on the finite set S, hence bijectively and with its inverse preserving S. Both S and T are K-linear spaces. The set of c with cS=T is exactly c0 K*, since c0^-1 c acts bijectively on S. Therefore the number of heavy directions is |K|+1 (including the two axes). Our hypothesis forces |K|>C.

Any direction represented by a nonzero point of W is now heavy: for a non-axis direction, a nonzero intersection S intersect c^-1 T is K-linear and has size at least |K|>C. Thus for every x in S* and y in T*, c=y/x belongs to c0K*. Fix y. It follows S* subset (y/c0)K*, so |S|<=|K|. Conversely S is a nonzero K-space, hence equality. Because 1 belongs to S and T, we get S=T=K.

For the direction of u, the set of eligible nonzero multipliers is det(u,v)^-1 K*. The closure established in (2) requires it to lie in K*, forcing det(u,v) in K*. The graph on W minus zero is thus a symplectic subfield graph: every nonzero vector has exactly s solutions in W to det(v,x)=1. Consequently e_B=s(s²-1)/2.

All s+1 represented directions must belong to A. Since a=q+1-b=q+2-s², this implies q>=s²+s-1>s². As K is a subfield, q is an integer power of s, necessarily of exponent at least 3. Thus e_B<=q/2. This completes the general bound, including arbitrarily large C (the estimate is nontrivial for fixed C as q grows).

## 5. Exact threshold C=1

With t=1 every represented direction has r_L>=2 and is heavy. If there is at most one, W is collinear, all internal determinants are zero, and b_A=b. Formula (1) gives -b. If two distinct directions are represented, choose nonzero u,v on them in W. Their sum is on a third distinct direction represented by W, so the heavy-direction count exceeds C+1. Section 4 then forces the stated subfield form, and (1) gives e_B-b=(s-2)(s²-1)/2.

For sufficiency, all represented directions lie in A. A surviving absolute point therefore loses just p0. A surviving affine vector on a represented direction has no B-neighbor: in the collinear case the determinant vanishes identically; in the subfield case all eligible multipliers on that direction lie in K*, and every corresponding point was deleted. A surviving affine vector on an unrepresented direction has injective determinant map on W, so at most one B-neighbor. In both cases it can lose at most one additional absolute neighbor. Its degree is at least q-1. C4-freeness follows by inheritance. This proves both directions of the classification.

## 6. Independent finite arithmetic check and scope

The companion Python program enumerates all binary additive subspaces of sizes at most q for q=4 and 8, and deterministic samples plus coordinate subfield planes for q=16 and 64. It directly counts det(v,x)=1 for every nonzero affine vertex v and x in B. For each C=1,2,3,4 and both pole choices it determines mandatory, optional and impossible absolute deletion directions from actual degree losses, then tests feasibility and maximizes b_A over all feasible A of the required cardinality. It checks the surplus bound and direction-count dichotomy, including the C=1 exact surplus formula. The q=16 square-subfield control is included even though it fails the C=1 direction budget; q=64 contains the positive s=4 construction.

The exact local output records 51 and 2110 exhaustively enumerated subspaces, plus 736 and 364 sampled subspaces respectively. A total of 12696 feasible parameter instances were checked; these are subspace/loss/pole combinations, not distinct labeled graphs. Finite checks do not establish the general theorem; the paper proof does. No comprehensive novelty review or separate external-agent review was performed.

This theorem rules out a broad linear-algebraic construction shortcut at N=q²-1, but not nonlinear deletion sets, arbitrary polarity hosts, independent graphs, or general covers. In particular the unrestricted global upper bound O(q^(3/2)) from generation 5 is not improved by this restricted theorem. The exact root still requires all-orders construction or an unrestricted obstruction for every fixed loss, not merely control of an additive family. All prior Lean sources and 73 checked declarations are unchanged; no new kernel result, root verdict, submission, or prize claim.
