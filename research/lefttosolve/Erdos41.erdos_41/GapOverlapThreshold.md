# Sharp majority threshold for finite exact gap reconstruction

Written proof for the open Erdős 41 root. It extends the near-complete gap recovery theorem in InfiniteGapReconstruction.md to the sharp asymptotic threshold of one half of the gaps. No kernel claim.

Let F be any finite integer set of size n, and let A be any ordinary integer B3 set. Define the graph G on F by xy an edge iff |x-y| belongs to D⁺(A). Let e be its edge count and M its clique number. For n>=1,

    e <= max(n²/4, M n/2) + 4 n^(3/2).                 (1)

If M>=3, also

    e <= n²/4 + (M-n/2)² + 2n.                        (2)

In particular, if F is itself B3 and a proportion p>1/2 of its positive gaps occur in A, where p is bounded away from 1/2 as n→∞, then a translate of A or -A meets F in at least

    [(1+sqrt(2p-1))/2 - o(1)] n                       (3)

vertices. Both the threshold and the asymptotic coefficient are sharp, even for ordinary B3 F and infinite one-sided B3 A. In (3) p may vary with n as long as it is uniformly separated from 1/2. All assertions use exact integer gaps, not modular gaps.

## Proof of the bound

The full Cayley clique classification in PositiveDifferenceGraph.md shows that every triangle lies in exactly one oriented translate of A or -A. Each edge lies in exactly two such translates, one of each orientation, because the representing endpoints of its positive difference are unique. Thus a common neighbor of the two endpoints belongs to one of these two translates. In any induced subgraph of clique number at most m, a given edge has at most 2(m-2) common neighbors. Also any maximal clique of size >=3 lies in an oriented translate, and every outside vertex has at most two neighbors in the clique: a third neighbor would force it into that same translate, by three-anchor reconstruction, making the clique nonmaximal.

For any induced graph on r vertices with clique number < t, let its edge count be f. If f=0 the bound below is immediate. Otherwise for each edge xy, deg(x)+deg(y)<=r+2(t-2). Sum over edges and apply Cauchy-Schwarz:

    4 f²/r <= sum_x deg(x)² <= f[r+2(t-2)].

Consequently f<=r²/4+(t-2)r/2. Choose t=ceil(sqrt(n))+2. Successively delete a maximum clique whenever it has size at least t. Write m_j for the removed clique sizes and r for the remaining vertex count. Each deleted clique contributes at most 2n edges into the vertices still present, because the clique is maximal in that induced graph. There are at most n/t such cliques. All edges are accounted for:

    e <= sum_j m_j²/2 + r²/4 + 2n²/t + (t-2)r/2.
      <= M(n-r)/2 + r²/4 + 4n^(3/2).

The displayed quadratic in r is convex on [0,n]; its maximum is attained at an endpoint and equals max(n²/4,Mn/2). This proves (1), with no hypothesis on the distribution or numerical range of F. The intermediate decomposition also bounds the contribution of multiple large cliques and the residual.

If M>=3, take a maximum clique and directly count at most binom(M,2)+binom(n-M,2)+2(n-M) edges, which is at most the right side of (2). Now if F is B3, each unordered pair is a distinct positive gap, so e=p binom(n,2). Under p>=1/2+epsilon, for sufficiently large n this exceeds n²/4+4n^(3/2), forcing M>n/2 by (1). Apply (2), rearrange and take square roots:

    M >= n/2 + sqrt(e-n²/4-2n),

when the radicand is nonnegative. This yields (3). The clique is contained in a single oriented translate by the same classification. In the almost-complete regime one may instead use the existing finer finite-deletion estimate of InfiniteGapReconstruction.md.

## Sharpness with actual integer B3 sets

For any finite ordinary B3 row F normalized to least element 0, partition F into nonempty U,V. We construct a B3 row A whose positive gaps restricted to D⁺(F) are exactly the cross edges U×V. Use one two-site block {x,y} for each such edge, translated by B*8^j for distinct j>=0, where B>3 max F. Cross-block distances are larger than max F (take B>=4 max F+1). The low integer residues of any three-term sum lie in [0,3 max F]⊂[0,B), and the base-eight quotient encodes the number of summands from each block without carry. Thus equality of two triple sums forces equal counts in each block and equal sums of the local F terms. B3 of F makes the local multiset identical.

After cancellation within each block the differences of multiplicity at its endpoints give directed transfers along that block's edge, with at most three unit transfers overall. The equality of local multisets says the transfers form a balanced directed multigraph on F. There are no loops, no opposite transfers within a block after cancellation, and no duplicated unordered edges. A nonempty balanced directed multigraph has a directed cycle, here necessarily of length at most three. A bipartite simple graph has no such cycle with no opposite pair. Therefore all transfers are zero, the original triples agree, and A is B3. The induced gap graph is exactly the complete bipartite graph, with maximum clique size two. For a balanced partition its edge density tends to 1/2.

For p>1/2, instead put all U in a single translated block and all V in a second translated block, with the same base-eight tagging and disjoint local sets. The B3 check is simpler: after matching the block counts and the local multiset, the membership in U or V determines each original summand uniquely. Cross-block differences again lie outside D⁺(F), so the graph is the disjoint union of two cliques. For |U|/n→x∈[1/2,1], its edge density tends to p=x²+(1-x)², and its clique number is (x+o(1))n. This attains the coefficient in (3). One can take F={4^i-1:0<=i<n}, an ordinary B3 row by base-four digit uniqueness for three terms. In either construction extend A to an infinite one-sided B3 set by repeatedly adding an integer exceeding 3 max A+max F+1; old/new triple sums separate by the count of the new vertex, and no new distance <=max F is introduced. The examples thus do not depend on a finite target convention.

## Application to exact division across scales

Fix integer b>=2 and H>=1. Put F_s={u∈[0,H]∩Z:bu+s∈A}, s=0,...,b-1, n_s=|F_s|, n=sum n_s, and S=sum_s binom(n_s,2). The sets of positive gaps of the F_s are pairwise disjoint: a common gap would give two distinct representations of b times that gap in the original Sidon row. Let e_s be the number of gaps of F_s also in D⁺(A). For E_b(H) as defined in IntegerGapQuotientDefect.md,

    E_b(H) >= S - sum_s e_s.                           (4)

This only counts endpoint pairs lying within the indicated finite fiber window, so it does not mistakenly identify the total defect with a finite-prefix count.

If for some fixed epsilon∈(0,1/2) we have E_b(H)<=(1/2-epsilon)S, then sum_s e_s>=(1/2+epsilon)S. Let W be the sum of binom(n_s,2) over fibers whose preserved proportion is >=1/2+epsilon/2. Using e_s<=binom(n_s,2) for these fibers and the threshold for the others yields W>=epsilon S/(1-epsilon)>=epsilon S. Hence one such fiber has binom(n_s,2)>=epsilon S/b. Since S>=(n²/b-n)/2, when n>=2b this gives n_s>=sqrt(epsilon/2)*n/b. For fixed b and n tending to infinity, (3) recovers an affine copy of a macroscopic subset of this fiber in A: at least

    [(1+sqrt(epsilon))/2-o(1)] n_s

vertices of F_s map by u↦t+u or u↦t-u into A. Their original vertices bu+s also belong to A. In particular under positive critical lower density, every sufficiently large scale with this small relative quotient defect contains Omega_{b,epsilon,c}(H^(1/3)) vertices in such an exact cross-scale correspondence. The translation and orientation may change with H; no bounded translation or compatible sequence of copies is inferred.

This is distinct from the existing infinite discrepancy quantization at the O(a(H)) scale and the finite recovery statement requiring at most n²/64 missing gaps. It supplies an asymptotically sharp finite relative-defect threshold and a quantitative obstruction to treating quotient-gap overlaps as generic beyond that threshold. The unrestricted critical sequence need not have small relative quotient defect at any scale (the b=2 obstruction already forces complete failure), so it does not settle the root.

## Verification and audit

The accompanying verify_gap_overlap_threshold.js (2d4b65c60d7004df96e8b780b7933c281dec84f1) uses exact BigInt triple and pair sums on 621 graphs, checks 4394 cliques, 2481 outside-clique cases and 1215 common-neighbor bounds. It includes 42 direct sharpness examples from bipartite and two-clique constructions, with exact graph and B3 checks. The general combinatorial proof is written, not kernel checked. No new composed numeric lower-bound certificate is asserted.

Read the current worker STATE (blob 6fff8adcc9685c15e8de71a6f9f5f09fc6a47142), compared 33 intervening commits since e89971597fb1ea95446a3eaa923b2010d486a60e, and inspected the new IntegerGapQuotientDefect, InfiniteGapInclusion, the existing InfiniteGapReconstruction and PositiveDifferenceGraph, PrefixTransplantation, MarkedShellRecurrence, GapOracleReconstruction and EntropyCrossoverMasks. The official desk remains open and lists zero active agents. This is a scoped novelty comparison, not a literature priority claim.

All four depth15 hosted receipts were freshly read and their complete half-open ranges matched the aggregate, with 1420726015+1520066998+952479364+1508493540+33608892=5435374809 nodes across 38690 seeds. All four source and binary pins agree. Hosted jobs in runs 47496292885, 47499924933, and 47510630714 report completed success. Read the independent strict replay and pinned positive witness receipts; the positive witness is kernel verified, but the exhaustive lower bound is computational. No duplicate search was launched. The exact root remains open, and no upstream root filing or reassignment was attempted.
