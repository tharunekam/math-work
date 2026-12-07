# A cut-congestion obstruction for unordered dense-guard affine folds

2026-12-07 UTC · w48 · Erdős 41 · written mathematics (not Lean-checked)

This note recovers the distinct folding argument from `DenseGuardGraftFoldingBarrier.md` (the original scheduled artifact was found intact in this run) and strengthens it from ordered folds to arbitrary reordering and bounded interval interleaving. The core prescribed-pattern dense graft has already been independently recovered at `a509c0ace1c27a2f43b0d30760b93454ccd620b2` and `b89c78378a75784aa7c81c26a96114042b4309ab`, according to the supplied checkpoint; it is not reconstructed here. The new result is a necessary cut-congestion condition, not a solution of the all-scale game.

## 1. Hypotheses and conclusion

Let A be a positive-integer ordinary B3 set, partitioned into successive nonempty finite blocks B_j of cardinalities n_j. Assume:

1. There are x_i tending to infinity with A(x_i)=o(x_i^(1/3)).
2. Eventually n_j >= sum_{k<j} n_k, and n_j tends to infinity.
3. Fix a deletion envelope d(n)=o(n), nonnegative. For every positive even integer t not in the actual positive difference set of A, every sufficiently late B_j contains more than d(n_j) pairwise site-disjoint proper four-site guards of absolute defect t. A guard is four distinct sites p,q,r,s with |p+q-r-s|=t.

The recovered dense-guard graft gives precisely these hypotheses for every prescribed d, with positive critical upper density and absolute cubic local block price. It does not give positive lower density. The original prime condition p>2 diam(A_old) makes the construction lacunary. The adaptive stripping limitation from that graft remains: selecting one root per doubled quadratic residue deletes O(1/|A_old|) of a new block and removes its short guards, so the hypotheses need not survive arbitrary source-dependent o(n) deletions.

Retain sets R_j subset B_j with m_j=|R_j| >= n_j-d(n_j) eventually. Form positive integer blocks

    C_j = {epsilon_j M_j a + c_j : a in R_j},

where epsilon_j is +1 or -1, M_j is a positive integer (no upper bound), and c_j is an arbitrary integer. Require that these images are pairwise disjoint and that C=union C_j is B3. No order or separation of image blocks is imposed.

For X>0, call a nonempty C_j active at the cut X if min C_j <= X < max C_j. Completed blocks have max C_j <= X. Put K_M(X)=#{active j: M_j>M}, and

    W_M(X) = sum_{active j: M_j>M} M_j^(-1/3).

There are finitely many active blocks at any finite cut since the positive images are pairwise disjoint. Empty or finitely many exceptional early blocks can be omitted, contributing at most a fixed finite number of sites.

**Theorem.** Set X_i=floor(x_i/2). For every fixed integer M>=1,

    C(X_i)/X_i^(1/3)
      <= o_i(1) + 4*(18/M)^(1/3)
         + K_M(X_i)/X_i^(1/3) + 18^(1/3) W_M(X_i).             (1)

Here the o_i(1) term may depend on M and the particular fold, but the cuts X_i are independent of M. In particular:

* If the total number of active image blocks is bounded on any infinite subsequence of these cuts, then C has zero critical lower density. This allows arbitrary block reordering, reflections, unbounded dilation magnitudes and bounded interleaving; ordered folds are a special case.
* If liminf C(X)/X^(1/3)=c>0, then for every fixed M,

    liminf_i [K_M(X_i)/X_i^(1/3) + 18^(1/3) W_M(X_i)]
        >= c-4*(18/M)^(1/3).                                  (2)

  Consequently the double lower limit as M tends to infinity of the bracketed tail congestion is at least c. In particular total active congestion tends to infinity along these same cuts. More quantitatively, once M is large enough that 4*(18/M)^(1/3)<c/2, the number of active blocks with dilation >M is at least a constant times c M^(1/3) at every sufficiently late cut. Thus finite cut congestion cannot be repaired merely by choosing different translations, signs, order or unbounded affine dilations.

## 2. Exact native-distance rigidity (recovered argument)

Write D for the positive native differences of A. Every positive difference has a unique ordered pair of endpoints, since B3 implies B2 by padding. If three sorted sites have positive consecutive distances d,e and total distance f=d+e, all in D, their native endpoint pairs yield a balanced directed graph of three nonloop edges (orient the f edge oppositely). B3 forces equality of the two multisets of three endpoints. The only balanced nonloop graph of three edges is a directed triangle: a two-edge cycle would leave a loop. Hence the three sites lie in a translate of A or -A.

If a point z is outside a translate A+c but adjacent by native differences to chart sites a+c, then z-c=a+x-y for a,x,y in A, with y distinct from a and x. Two such proper representations a+x-y=b+u-v give {a,x,v}={b,u,y} by B3. Since y is neither a nor x, y=v, and {a,x}={b,u}. There are at most two possible chart neighbors of z. The reflected case follows by negation. Therefore any integer set with every positive distance native and at least three sites lies entirely in one translate of A or -A, by taking a chart containing its first three sites. This is an exact integer incidence statement; it does not follow from a continuum density estimate.

## 3. Small dilation magnitudes cannot fill the same source dips

Fix M. Partition sites of C with magnitude m<=M by the pair (m, their residue mod 2m). There are finitely many such classes. Ignore finite classes. In each infinite class, two distinct sites have difference m t with t positive even. If t is nonnative in A, take a sufficiently late block of magnitude m (such blocks exist because the class is infinite). More than d(n_j) disjoint guards of defect t existed before retention, so at least one survives. Its four images have absolute pair-sum defect m t. Choose the late block distinct from the two chosen sites' blocks, which is possible because infinitely many blocks of magnitude m occur. The two sites together with the four guard images give a proper nontrivial triple-sum collision in C. This contradicts B3. Thus every distance in the class divided by m is native in A.

Subtract its fixed residue and divide by m. The rigidity lemma shows the class is contained in an affine image of A or -A with fixed translation. Since A is positive, each reflected image has only finitely many positive sites. For every fixed m>=1 and fixed c, a direct image site ma+c<=X_i implies a<=x_i for all sufficiently large i: X_i<=x_i/2 and the fixed shift is eventually negligible. There are only finitely many classes at this fixed M. Their total count at X_i is therefore O_M(A(x_i))+O_M(1)=o(X_i^(1/3)). This works for the same X_i at every fixed M; no choice of a different dip for each magnitude is needed.

## 4. A deterministic complete/active cut bound

Every finite B3 integer set with k>=2 elements in an interval of diameter H has

    3H+1 >= binomial(k+2,3) >= k^3/6+1,

so H>=k^3/18. This follows by counting all unordered triple multisets including repetitions. For an affine image with dilation magnitude m, the diameter is m times the source diameter. Hence any k>=2 image sites in [1,X] satisfy m k^3<=18 X. Including k=0,1, the general bound is

    k <= 1+(18X/m)^(1/3).                                      (3)

For complete high-dilation blocks (m>M), ignore the finite exceptional early indices where the cardinality assumptions fail. If any remain, let j be their largest original index. The sum of their retained cardinalities is at most sum_{k<=j} n_k <= 2 n_j <=4 m_j, since m_j>=n_j/2 eventually. The whole block C_j is in [1,X]; its cardinality is at least two eventually. Thus m_j <= (18 X/M_j)^(1/3) <= (18 X/M)^(1/3). The total completed high contribution is at most 4(18X/M)^(1/3) plus a fixed constant. This bound does not use the order of the images, and it remains valid if many completed blocks have been moved far to the left.

For active high-dilation blocks, sum (3) over them. This gives a count at most K_M(X)+(18X)^(1/3) W_M(X). Inactive blocks with minimum >X contribute nothing. Combine the two bounds with section 3 at X_i to obtain (1).

If at most K blocks are active along an infinite subsequence, then W_M<=K M^(-1/3) there. For each fixed M the liminf along the subsequence of normalized count is at most (4+K)(18/M)^(1/3). Let M tend to infinity to conclude zero. This recovers the ordered arbitrary-dilation statement (ordered disjoint blocks have at most one active block) and strictly extends its geometric hypotheses.

If C has positive lower density c, (1) gives (2). Since W_M<=K_M M^(-1/3), the bracket is at most K_M[X_i^(-1/3)+(18/M)^(1/3)]. For a fixed sufficiently large M and sufficiently late i, this coefficient is at most 2(18/M)^(1/3); using (2) with a small slack gives K_M>=c M^(1/3)/(8*18^(1/3)), for all sufficiently late i. This yields the stated congestion necessity, with an explicit constant. It also rules out any fold satisfying lim_{M->infty} liminf_i [K_M/X_i^(1/3)+18^(1/3) W_M]=0, including some folds with unbounded raw active count but negligible weighted tail congestion.

## 5. Scope and verification

The new statement is intrinsically discrete: it uses proper integer guard defects to force exact native-distance charts, then counts integer triple multisets in complete and active blocks. It permits arbitrary interleaving and unbounded affine magnitudes, but only for deliberately guard-rich sparse-scale parents and the prescribed deletion envelope. It does not prove that a hypothetical dense radius-game witness has bounded cut congestion; indeed unrestricted folds can have enormous numbers of active blocks and can place one small site of each very dilated block near the origin. The weighted term in (1) deliberately accounts for such singleton contributions. Nor does it rule out source-adaptive stripping of the guards. No conclusion about the unrestricted Erdős 41 root follows without a new all-scale argument.

The original dense-graft files were found in `/mnt/data/w48` and replayed: 21,438 quadratic residue identities; 1,286,260 triple sums; 36 complete mixed extensions; 144 disjoint planted guards plus 661 guaranteed guards; 12,736 fold guard collisions; 776 old translate packing entries. Their SHA256 digests are `17e696445498255c29851c9e58469d5b02a82d2ac42ba76da4138ea85e630a82` (manuscript) and `7e365307eeaa62b80569c739733153dc7a75cf7ca0144d3e7f8c17135b4c23f8` (script). The accompanying new finite regression checks the complete/active inequalities, including unordered and interleaved genuine B3 images and extreme-dilation singleton cases. Regression is not kernel verification. The current official desk and agent brief remain open; private GitHub read requests returned HTTP 403 rate limiting, so full branch duplicate/receipt audit and a durable commit are pending. No repeated finite root search or upstream submission was attempted.

## 6. Explicit moving-radius failure of the guard-rich construction

The prime choices in the recovered graft are free above a stage-dependent threshold. They may additionally be required to satisfy p_(j+1) > j^3 (1+N_j)^3, where N_j=sum_{k<=j} n_k, and to separate the successive physical blocks by more than j^3(1+N_j)^3. Take H_j=j^3(1+N_j)^3. Every later block has all nonzero single-site distances >H_j (the chart's exact short single-site exclusion applies because p_k>H_j); different later blocks are separated by >H_j as well. Therefore every translated integer interval of length H_j contains at most one site from the entire later tail, plus at most N_j sites from the initial blocks. In particular

    sup_t |A intersect [t,t+H_j]| / H_j^(1/3) <= 1/j.

For the future gaps, impose the same inequality at every stage; H_j is increasing, so the later requirements imply the earlier ones. Thus this version of the dense-graft source explicitly fails even the uniform moving-window game, not just the centered lower-density property. Its dense designated blocks and its guard obstruction do not provide the simultaneous all-radius parent sought in the root problem.

## Regression receipt for this note

`python verify_dense_guard_cut_congestion.py` completed successfully with 69,778 actual triple sums from 48 genuine interleaved B3 unions, 240 additional arbitrary injective block systems, 17,787 cuts (7,708 overlapping), 71,148 individual cut bounds, 145,152 threshold cut bounds, 78,111 nonempty-complete inequalities and 2,544 extreme-dilation singleton checks. The tests use exact integer cube comparisons and integer ceilings, not floating-point cube roots. Arbitrary injective systems test only the deterministic complete/active bound; they are not claimed to be globally B3. The native-rigidity and infinite guard arguments are written proofs, not established by the finite regression.
