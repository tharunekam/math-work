# Odd-field polarity construction with absolute-fiber deletion

## Scope and provenance

Existing offered forbidden-order support, generation 14, registry claim 73b5055cdc52d71ef61462590292895cf74edf0d. W9061569 owns the root; W103 owns the spanning-factor direction. Exact registered H2 is in c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. The previous support proofs #805–#808 (including odd-field interval #807 and deletion-free endpoint #808) build on classical affine polarity graphs. This is a continuation of that construction, not a priority claim.

## Theorem 1 (uniform odd-field interval extension)

Let q be an odd prime power, and k an even integer with 4 <= k < q. Define L = min(k-1,q-k), which is positive and odd. Every integer order in

    k(q+1) - L - 1 <= N <= k(q+1) - 1

admits a simple k-regular quadrilateral-free graph. In combination with #807 and its preceding upper-band construction, the attainable interval is [k(q+1)-L-1,q²+q+1]. In particular, when 2k <= q+1 the entire interval [kq,q²+q+1] is attained for odd fields as well. The new lower segment is proved independently below.

### General deletion lemma

Use a symmetric subset R=-R of F_q containing 0, of odd size s <= k-1. Pick k-1 distinct nonzero base coordinates a satisfying -a²/2 not in R. Take full affine fibers for these bases and a partial zero fiber with coordinates F_q \ R. Between distinct affine points (a,x),(b,y) use x+y=ab, including the internal edges. The initial full fibers have exact degree k at all points except the following two disjoint sets: the s points with coordinates -R=R, which lose their neighbor in the zero fiber, and the absolute point a²/2, whose loop is absent. Each of these s+1 points has degree k-1, since a²/2 is not in R by symmetry. Every point of the zero fiber has degree k, as 0 was deleted and the internal involution x -> -x preserves its complement.

For each nonzero fiber a, let P_a be the number of internal pairs {x,a²-x} contained entirely in R. The full internal matching has (q-1)/2 edges. Exactly s-P_a of these edges meet R (all its points are nonabsolute). Thus the number of available internal edges avoiding all initial deficient points is (q-1)/2-s+P_a. If

    2 P_a >= s - (q-k),

there are at least (k-s-1)/2 available pairs. Delete exactly that many and add one hub I_a adjacent to the s+1 initially deficient points and the k-s-1 distinct endpoints just deleted. Each full vertex now has degree k, and each hub has degree k.

This gives N=kq-s+(k-1). If q-s>=k, optionally delete k/2 internal pairs in the zero fiber and attach a new hub to their endpoints. This preserves exact degree, and gives N=kq-s+k. No vertex or edge changes outside this specified construction are required.

Every graph so obtained is C4-free. Indeed, two distinct affine points have at most one common affine neighbor because subtraction yields (a-b)c=x-y, and if a=b then x!=y so there is no solution. A shared hub requires both affine vertices to lie in the same fiber, where they have no common affine neighbor. An affine point and a hub share at most one neighbor because the former has at most one neighbor per specified fiber. Distinct hubs have disjoint neighborhoods. Deleting edges cannot increase these common-neighbor counts. The graph is simple by construction.

### Choice of R and the interval

For each odd 1<=s<=L, write R={0} plus (s-1)/2 opposite pairs from F_q*. Let S=-Squares/2, the set of nonzero coordinates -a²/2. Each member of S has two distinct nonzero preimages a.

If q=3 mod 4, -1 is nonsquare, so every opposite pair contains exactly one element of S. The chosen R rules out exactly s-1 bases, leaving q-s>=k eligible nonzero bases.

If q=1 mod 4, -1 is square, so (q-1)/4 opposite pairs lie outside S, and the other (q-1)/4 lie in S. Prioritize pairs outside S. The number of forbidden bases is max(0,2s-q-1); hence the number of eligible nonzero bases is q-1-max(0,2s-q-1)>=q-s>=k. In either case k-1 eligible bases exist.

Now s<=q-k, so the deletion-lemma condition holds automatically (P_a>=0), and q-s>=k permits both choices for the zero hub. Their orders are k(q+1)-s-1 and k(q+1)-s. As s runs through 1,3,...,L the paired offsets cover every integer 1,...,L+1. This proves Theorem 1.

## Theorem 2 (a lower isolated coset endpoint)

For q=1 mod 4, write chi for the quadratic character with chi(0)=0, and epsilon=-chi(2). Suppose k is even and

    (q+3)/2 <= k <= (3q-1+2 epsilon)/4.

Then N=k(q+1)-(q+3)/2 is attainable.

Choose R={0} union (F_q* \ S), of size s=(q+1)/2. Since -1 is square, R=-R and every nonzero base is eligible. The assumption k>=(q+3)/2 ensures s<=k-1. Multiplication by a² preserves R, so the intersection size |R intersect (a²-R)| equals |R intersect (1-R)|. The indicator of R on nonzero x is (1+epsilon chi(x))/2, since chi(-1/2)=chi(2). On x other than 0,1, expand the product of the two indicators. The character sums of chi(x) and chi(1-x) over these x are both -1. Also sum_x chi(x)chi(1-x)=-1: complete the square in x(1-x), using chi(-1)=1, and count solutions y²=t²-b for b=1/4, where (t-y)(t+y)=b gives q-1 solutions. The omitted 0,1 terms in the character product are zero. The nonendpoint contribution is (q-3-2 epsilon)/4. The two endpoints contribute 2 if epsilon=1 and 0 otherwise. Thus

    |R intersect (1-R)| = (q+1+2 epsilon)/4.

The fixed point a²/2 is not in R, so twice P_a equals this intersection size. The upper bound on k is precisely 2 P_a >= s-(q-k). Apply the deletion lemma without the zero hub. This gives the asserted N. This theorem may add an isolated lower order beyond Theorem 1; it does not claim the intervening orders.

## Exact finite regression

The adjacent verify.mjs was executed as the same JS function whose source was committed at d734f62d4722d36fd65f452ab0737510db2aa666 (blob f009e0bab9abee5633cbd01c8bb22b497cf71663); read-back contents matched the executed function source exactly. It checks field inverses, eligible-base counts, coset intersections, constructs the actual graphs, performs every deletion and hub insertion, and checks all degrees, looplessness, edge symmetry and common-neighbor uniqueness. It exhausts s and k in its field list for q<=27, uses both endpoints of s for larger fields, and tests all qualifying coset endpoints in the listed fields.

15 finite fields; 753 graphs (724 uniform-interval, 29 coset), 409,676 vertices, 136,051,907 unordered neighbor-pair checks, 87,903 matching-edge deletions, 251,900 hub edges, 362 eligibility checks, and 3,304 coset intersection checks. All assertions passed. This is finite regression, not a proof of the universal result by computation.

## Limits

Neither construction closes a new asymptotic fixed-offset H2 band: the extra orders lie below the earlier construction's lower endpoint and below the relevant near-square search for the near-full field degree. The registered missing-order hypothesis and Ramsey root remain open. Written mathematics with exact computational regression only, not a native Lean theorem. Independent owner review requested; no upstream filing or independent root statement review.
