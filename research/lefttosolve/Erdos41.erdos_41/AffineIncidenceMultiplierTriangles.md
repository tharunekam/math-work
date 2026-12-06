# Exact affine incidence and multiplier triangles at critical scales

Written partial theorem for Erdos41.erdos_41. No root proof and no Lean verification claim. This is an exact arithmetic restriction, not a continuum approximation, and is uniform in nonzero coefficients and in the size of the B3 target. It also refines the finite marked recurrence result.

## 1. Affine incidence via signed paths

Let X,Y be finite sets of real numbers, with cardinalities u,v, and let T be any B3 set of real numbers (possibly infinite). B3 here means uniqueness of unordered triples with repetition. For nonzero real a,b and any c, form the bipartite graph with an edge (x,y) precisely when the label z=a*x+b*y+c is in T. Write e for its edge count. Then

    e <= 8 max(u,v)   or   e^3 <= 256 (uv)^2.                  (1)

In particular if u,v<=m then e<=8 m^(4/3). Empty sides are trivial.

The edge coloring by z is proper because a,b are nonzero. Consider any nonbacktracking length-three path from a fixed left endpoint x to a fixed right endpoint y, with successive labels z1,z2,z3. Their signed sum z1-z2+z3 equals a*x+b*y+c. For two such paths the equality of signed sums is a three-sum equality

    z1+z3+z2' = z1'+z3'+z2.

B3 makes the two multisets identical. Because z2 differs from both z1,z3 by properness, it must equal z2'. Cancellation gives {z1,z3}={z1',z3'}. A starting vertex and an ordered list of edge colors determine a unique path. Hence there are at most two nonbacktracking paths for each ordered left/right endpoint pair, and in the two-path case the color sequences are reversals (with the middle label unchanged). The proof permits the two outer labels to agree; in that case there is at most one path. Thus the total number of length-three paths is at most 2uv.

If e>8 max(u,v), repeatedly remove left vertices of current degree less than e/(4u) and right vertices of current degree less than e/(4v), with thresholds defined using the original e,u,v. The total removed edges are at most e/2. In the remaining graph every degree on the left minus one is at least e/(8u), and similarly on the right. Each surviving edge is the middle edge of at least e^2/(64uv) nonbacktracking length-three paths (one extension at either endpoint). Counting these paths from left to right gives at least e^3/(128uv). Comparison with 2uv proves (1). All assertions also apply to rational coefficients, with exact denominator clearing, and the constant does not depend on T.

The factor two in the path bound is necessary: X={0,1,-3}, Y={0,4,3}, T={0,1,4}, a=b=1,c=0 give a six-cycle. This example does not assert sharpness of the incidence exponent.

## 2. Uniform weighted three-input incidence

Let X,Y,Z be finite sets of cardinalities at most m, where Y,Z are Sidon sets (unique unordered pair sums with repetition), and let T be any Sidon target, possibly infinite. For nonzero a,b,c and arbitrary d, the number J of ordered records (x,y,z) in X*Y*Z satisfying

    a*x+b*y+c*z+d in T

obeys

    J^2 <= 5 m^4.                                          (2)

For each weighted pair value w=b*y+c*z let r(w) be its representation multiplicity, and W the finite support. Equal weighted pair sums have either both coordinates equal or both different. In the latter case the ordered pair (y,y') uniquely determines the directed difference z'-z, and hence at most one ordered pair (z,z'), by Sidon of Z. Therefore sum_w r(w)^2 <= |Y||Z|+|Y|(|Y|-1)<=2m^2. No bound on the maximum r(w) is needed, even for opposite coefficients and identical input sets.

For each w let D(w) count x with a*x+w+d in T. The graph between X and W has no four-cycle: two different x,x' give a fixed nonzero directed difference a*(x-x') in T, and two different w would give two different representing ordered pairs. Thus sum_w binom(D(w),2)<=binom(|X|,2). Also sum_w D(w)<=|W|+binom(|X|,2) because D<=1+binom(D,2) for nonnegative integer D. It follows that sum_w D(w)^2 <= |W|+3 binom(|X|,2)<= (5/2)m^2. Cauchy-Schwarz applied to J=sum_w r(w)D(w) proves (2). This bound needs only Sidon of the target, not B3, and remains independent of its size and the coefficient heights.

## 3. Multiplier triangles in actual finite difference sets

Write D(F) for the positive differences of a finite ordinary integer B3 set F of size n. For any fixed positive integers r,s, uniformly in r,s,

    |{d>0: rd, sd, (r+s)d in D(F)}| <= 16 n^(4/3).          (3)

For each such d the three directed difference identities give an equality of three-term sums of vertices of F. Equivalently orient the rd and sd edges upwards and the (r+s)d edge downwards. By B3 their endpoint multiplicities balance. This is a balanced directed multigraph of three arcs without loops or opposite directed edges (the third length is strictly larger than either other length). It must be a directed triangle. For r=s the two upwards arcs would be identical by Sidon, so this case is impossible, as in the existing no-double-gap lemma. For r!=s the triangle has sorted vertices x<y<z whose consecutive gaps are rd,sd in one of the two possible orders. In the first order z=(1+s/r)y-(s/r)x; in the second use the reversed ratio. Each such ordered vertex triple specifies at most one d. Apply (1) with X=Y=T=F and these nonzero coefficients, then add the two bounds.

This counts only actual gap witnesses in F, not all gaps of an infinite row with remote endpoints. It strengthens the existing single-ratio and two-gap reconstruction restrictions by forbidding simultaneous Schur configurations at a large proportion of finite-prefix gaps.

For an infinite hypothetical positive-lower-critical-density B3 set A, take H large, integer B>=2, base gap set G=D(A intersect [0,H]), and F=A intersect [0,BH], n=|F|. For each d in G define

    M_d = {j in [1,B] : jd in D(F)}.

Summing (3) over positive ordered pairs r,s with r+s<=B gives

    sum_(d in G) |{(r,s): r,s,r+s in M_d}| <= 8 B(B-1)n^(4/3).   (4)

The pairs are ordered and repetitions permitted. Consequently all but at most 8B(B-1)n^(4/3) base gaps have a sum-free M_d (no positive Schur triple, including repeated summands). If |A intersect [0,H]|>=c H^(1/3), then |G|>=constant_c H^(2/3) for large H; the elementary B3 triple count gives n=O((BH+1)^(1/3)). Thus for B=o(H^(1/11)) the fraction of exceptional base gaps tends to zero, uniformly along such critical scales. In particular for fixed distinct b,c and b+c<=B, the three finite-witness overlap events at these ratios cannot all occur on a positive fraction of the base gaps. For fixed b, the events at b and b+1 cannot simultaneously occur on a positive fraction because 1 is always present. More generally every finite ratio family is asymptotically constrained by all its Schur relations.

There is also an averaged bound that avoids the B^2 cost in the exceptional fraction. If S subset [1,B] has k members in increasing order, the jth member x has k-j larger members y, and at most B-k of the distinct positive differences y-x lie outside S. Thus its number of positive Schur records is at least max(0,2k-B-j). Putting t=max(0,2k-B), the total ordered Schur count is at least t(t-1)/2. In particular (4) implies

    sum_(d in G) t_d(t_d-1) <= 16 B(B-1)n^(4/3),
    t_d=max(0,2|M_d|-B).

For fixed epsilon>0 and B>=1/epsilon, the proportion of base gaps with |M_d|>=(1/2+epsilon)B is O_epsilon,c(B^(4/9) H^(-2/9)), tending to zero for B=o(H^(1/2)). This is a necessary local restriction, not a proof that a dense critical candidate preserves any positive fraction of gap multipliers. The bounds use finite-prefix witnesses and cannot be substituted for full infinite-oracle defect counts.

## 4. Exact affine avoidance in marked recurrence patterns

Keep the setting of MarkedShellRecurrence.md: Q1,Q2,Q3 are pairwise disjoint subsets of an integer B3 set A, each of size at most m, and S=Q1+Q2+Q3. The color decomposition of every s in S is unique. For a finite pattern P of h distinct integer offsets, call z a valid translation if z+P is contained in S. There are 3h labeled slots in the resulting colored rows.

A two-slot test specifies two different slots, a nonzero pair of real coefficients a,b, an intercept c, and any fixed B3 target T (possibly A itself, possibly infinite). It is bad if a*x+b*y+c lies in T for those slot values. A three-slot test specifies three different slots **lying in at most two rows**, three nonzero real coefficients, an intercept and a Sidon target; it is bad if the corresponding affine combination lies in that target. All tests may vary with the scale, but must be fixed independently of the translation z. With K2 two-slot tests and K3 three-slot tests, the number of valid translations either sharing any vertex between distinct rows or bad for any test is at most

    6 binom(h,2)m^2 + 8 K2 m^(7/3) + sqrt(5) K3 m^2.       (5)

Proof: for any two distinct rows their fixed nonzero difference t gives a six-slot signed equation. Shared vertices are necessarily in the same color. If exactly one color is shared, the remaining four slots have disjoint positive and negative supports; fixing any one slot determines all four, by subtracting the fixed-t equations of two records, canceling the agreed slot, and applying B3 to the remaining three-term equality. Within a record no opposite-sign cancellation is possible, and the disjoint colors force remaining matching slots. There are at most m choices of the fixed slot and m choices of the common vertex. If exactly two colors are shared, the remaining directed difference t fixes both remaining endpoints by Sidon, and there are at most m^2 choices of shared vertices. All three colors cannot be shared at nonzero t. This yields at most 6m^2 exceptional translations for each row pair.

After discarding such translations, the same cancellation argument on six slots shows that any three specified slots of two rows determine the full pair: compare two records at the same t, cancel the three agreed slots, and use B3 and disjoint supports/colors. This is also the three-slot projection bound from MarkedShellRecurrence.md. A single row is determined by its three slots.

For a two-slot test the count of bad projected pairs is at most 8m^(4/3) by (1); each pair has at most m completions after choosing any third slot within the relevant row or row pair. For a three-slot test the count of bad projected triples is at most sqrt(5)m^2 by (2), and each projected triple has at most one completion. The union bound proves (5). No three-slot injectivity is asserted for slots spanning three different rows.

In particular on any critical shells with a fixed h-row pattern having at least beta*m^3 translations for some beta>0, all but o(m^3) of those translations simultaneously avoid K2=o(m^(2/3)) two-slot tests and K3=o(m) three-slot tests. This includes exact relations with arbitrary vertices of the entire infinite row as targets, not just other marks or vertices in the shell. For example one can forbid every relation

    lambda1*x+lambda2*y+lambda3*z = c0,   z in A,

where x,y are distinct marked slots, all lambda_i are nonzero integers of magnitude <=L, and |c0|<=L, and similarly every four-variable relation using three marked slots in at most two rows and one arbitrary A vertex. For fixed h the respective test counts are O_h(L^4) and O_h(L^5), so both exclusions hold simultaneously for L=o(m^(1/6)). Divide by the coefficient of the target to apply the tests. This permits coefficient heights growing polynomially in the shell population, with exact arithmetic, without requiring separation of the associated limiting real linear forms.

The conclusion can be combined with any fixed marked prescription whose actual translation count is Omega(m^3), as in the recurrence theorem, because the number discarded is o(m^3). It does not assert that the limiting real marks avoid equalities (near-equalities have not been controlled), nor rule out the recurrent patterns themselves. It shows that attempting to close the root by forcing a bounded-coefficient three- or four-variable affine coincidence among these exact marks must use more than their existence and positive translation density. Conversely a hypothetical critical row must obey the quantitative affine and multiplier restrictions simultaneously with the earlier residue/carry and signed-packing constraints.

## Verification and scope audit

The separate exact BigInt script verify_affine_incidence.js (commit ee8f540fc2d50e08098f0d866ed5d190f24b7e55) passed 481 affine graphs, 17,830 edges, 22,996 length-three paths, 231,050 endpoint checks and 96 double-path reversal checks. It also checked 320 weighted graphs, 40,561 weighted records by direct triple enumeration, 1,280 weighted energy inequalities, 10,560 multiplier-shape cases, 864 actual triangle endpoint identities and 9,589 finite Schur lower bounds. The tests are finite regression checks, not formal verification of the proofs. No finite minimax search was repeated.

Read worker STATE blob a63f392559a1a0179a3b09c12f09fafef78ee595; compared 15 intervening commits since 8468e773700ae4dde1df4162807f705b58a96ccb. The concurrent changes are primitive quartic mass, weak Minkowski grid/primitive quad degree and additional hosted finite receipts; no overwrite of those files. Read the existing MarkedShellRecurrence, RankLossPrefixGraft, GapOverlapThreshold, IntegerGapQuotientDefect and InfiniteGapReconstruction sources. The official desk's current brief still reports the root open, zero agents, and its checked constant upper bound, not a proof of vanishing. No desk note states these affine-incidence or multiplier-triangle bounds; this is scoped novelty, not a literature priority claim.

The original four depth-15 range receipts were re-read. Their contiguous ranges [80,9732), [9732,19385), [19385,29037), [29037,38690) and visits 1420726015+1520066998+952479364+1508493540, together with local opening 33608892, give 5435374809 visits and 38690 seeds; source and binary SHA256 pins agree. All jobs in hosted runs 47496292885 and 47499924933, and the positive witness job in 47510630714, report completed success. The positive witness is kernel verified, the exhaustive global optimum is computational. No composed numeric lower-bound certificate or new root proof is claimed. The unrestricted critical case remains open.

## 5. Tolerant affine incidence: absolute errors below the two-fifths scale

The preceding exact result can tolerate much more than a union bound over possible intercept errors. Let X,Y be finite ordinary integer B3 sets of sizes u,v, T any ordinary integer B3 target, |a|,|b|>=1 real, c real, and W>=0. Join x,y if there is t in T such that

    |a*x+b*y+c-t| <= W.

Choose one such integer t as the edge label. Let L=ceil((36W+6)^(1/3)), the uniform bound on the number of B3 vertices in an interval of length 2W. Indeed r vertices in such an interval yield binom(r+2,3) distinct sums in an interval of length 6W. For each fixed vertex and label, at most L incident edges have that label: the other vertex lies in an interval of length at most 2W because the corresponding coefficient has magnitude at least one.

The edge count e now satisfies

    e <= 8L max(u,v)   or   e^3 <= 256 (floor(6W)+1)L^2 (uv)^2.   (6)

To prove this, count only length-three paths whose middle label differs from both outer labels. Their signed labels t1-t2+t3 lie within 3W of the same affine combination of the endpoints. For every possible integer signed value, there is at most one reduced signed representation up to interchanging the two positive labels: comparing two records gives equality of three-term multisets, forces their middle labels equal, and cancels them. There are at most floor(6W)+1 possible integer values and two orientations. For fixed endpoints and ordered labels, the first and last edges determine at most L possibilities each for their inner vertices, hence at most L^2 paths. Consequently there are at most 2(floor(6W)+1)L^2 paths per endpoint pair.

If e>8L max(u,v), perform the same degree pruning as in section 1. Each surviving central edge has at least e/(8u) and e/(8v) choices of adjacent edges of different label at its two endpoints: the degrees are at least e/(4u), e/(4v), and at most L incident edges are excluded. This counts at least e^3/(128uv) paths. The upper bound proves (6).

For u,v<=m, (6) gives

    e = O((W+1)^(1/3)m + (W+1)^(5/9)m^(4/3)),              (7)

with an absolute constant independent of coefficient magnitudes and of T. In particular e=o(m^2) whenever W=o(m^(6/5)). This is an absolute near-incidence theorem, not an approximation of the B3 hypothesis; the target still has exact uniqueness.

It extends section 4: given a pair of marked slots x,y and any three nonzero integer coefficients lambda1,lambda2,lambda3, a fixed intercept c0, and an arbitrary vertex z' in the infinite row A, exclude the relation

    |lambda1*x+lambda2*y+lambda3*z'-c0| <= W.

Apply (7) to the target -lambda3*A, still an integer B3 set, and multiply by at most m completions for each projected pair. The bad translation count after discarding shared vertices is

    O((W+1)^(1/3)m^2 + (W+1)^(5/9)m^(7/3)).

For any fixed finite list of such tests this is o(m^3) at W=o(m^(6/5)), or W=o(N^(2/5)) in critical shells where m is comparable to N^(1/3). For K tests growing with m the explicit bound permits K(W+1)^(5/9)=o(m^(2/3)) and K(W+1)^(1/3)=o(m). For three marked slots in at most two rows, the four-variable relation with nonzero integer coefficients is excluded for W=o(m): apply the exact weighted bound (2) separately to the at most floor(2W)+1 integer error shifts. These results can be imposed on the positive-density marked recurrence prescriptions simultaneously, with no assumption that the continuum limiting marks avoid exact or near-affine relations on a macroscopic scale.

Regression script verify_near_affine_incidence.js (commit 1ee24e0064d6270a165760c6fb7e4b390a6f2208) independently checked 420 near-incidence graphs, 8,437 edges, 9,868 local label multiplicities, 106,814 reduced-color paths and signed interval identities, 64,614 endpoint bounds and 40,765 repeated signed-label checks. The marked-row check on 23 finite B3 sets (including the depth-15 witness) covered 114,860 row pairs, 55,840 nonsharing pairs and 1,116,800 exact three-slot projection checks. No enumeration of optimal rows was performed.

## Subsequent CI and overlap audit

The later concurrently committed bose-field-stages-hosted.json receipt at source 8b483d22612053a0a6a1b3970e3779da630b6da0 exposed an existing natural-number path lemma in finite-packing/SumIncidencePaths.lean. Thus the at-most-two additive-path observation in section 1 is shared with existing independent branch work, not a wholly new observation. The uniform incidence count, weighted three-input theorem, multiplier application, marked avoidance and tolerant signed-color path bound are the extensions developed in this note. The receipt for the additive path module was a failure (unknown omega tactic and sorryAx from failed goals), not kernel verification. The missing Omega import was repaired at e4ada41355ea0b31c12e2a6d5991b423ff16db29. The separate ProjectiveChartTraces failure referring to a private shiftDigits in its public definition was addressed at 01db16ee698004efd49ccbd1b855f4a389dd35a0. Both source edits used the current file blob SHA, preserving independent work. Hosted runs for the latter commit were pending when inspected; neither repair is promoted to a successful verification before a passing receipt. Other concurrent modules have unresolved or superseded failures; no root or numeric certificate claim is based on them. The new affine results remain written proofs with regression checks.
