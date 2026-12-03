# Height four in the first-departure corridor

Paper and standalone executable result, 3 December 2026. This is not the registered root theorem; no kernel verification is claimed.

Assume the complete binary prefix through B, first departure B<A<2B, and the root's uniqueness and gap assumptions. Let Q divide B be a power of two and s=log₂(B/Q). If s≥10, B≤N and N+1.278B≤2A, then no entire ray N+tQ has shortest length at most four. The exact sufficient room ωₛ for 7≤s≤35 is in height4_room.json; for larger s one may use the s=35 entry. For s=7,8,9 conservative bounds are 1.798,1.501,1.352 times B respectively.

Use the verified paper/executable thresholds τⱼ for height-three rays in the sibling resume-basis/HEIGHT_THREE_CORRIDOR.md, including the independently replayed stage18. In the stages here it suffices to round τ₇,…,τ₁₇ upwards in thousandths to 483,342,252,200,166,149,141,129,122,119,117, respectively, and to use 116 thousandths for j≥18. A full arithmetic progression of rank at most two is impossible by the established positive-difference bound and quadratic block count.

## Transfers and protected residuals

Inspect a stretch of W consecutive sites before 2A on the proposed ray. If R(n) at one site includes a digit <Q, use the fractional transfer from LOCAL_DESCENT.md with h=4. Retain as base all coins ≥B; the smaller coins are distinct binary digits. As there is at least one base coin and one fractional digit, filling the least missing grid positions to reach five coins only uses Q,2Q,4Q, of total at most 7Q. A last failed suffix gives a ray at n'≤n+7Q of height h'≤4, with 2^{h'}Q'≤8Q. If h'=4 then Q'≤Q/2, the start is n+sum F≥n, and the stage advances. If h'=3 then Q'≤Q; keeping 0.7B unused before 2A suffices for the prior height-three contradiction. Smaller heights are already impossible.

If there is no fractional digit, select an actual coin C≥B in every R(n), taking a nonbinary coin when present and B otherwise. There is at most one nonbinary coin as n<2A. Relative to the first test site, all selected centers have integer Q-coordinates and every target t=0,…,W−1 is c+e, with e a sum of at most three powers through normalized 2^s. Repetitions of any residual power are allowed in this relaxation.

A center C and any at most two distinct powers strictly below B form their specified unique optimum, by RANK_STEP and the rank≤2 obstruction. Also C with a three-element mask U of distinct powers <B forms its optimum if j=log₂(B/min U)≥7 and sum(U)/B+τⱼ<0.7, provided C+0.7B≤2A. Indeed deleting min U gives the already protected optimum at its predecessor. If the whole triple mask failed, RANK_STEP forces a rank-three ray starting at C+sum U with step min U, contradicting its τⱼ corridor. All proof sites below leave this reserve.

For each protected mask U of w≤3 powers that are multiples of Q, and any V of at most w powers from Q through B including repetitions, prohibit the nonzero distance |sum U−sum V| between actual centers. An alleged pair would contradict the specified unique optimum at one center through the alternate payment at the other. The candidates differ since the larger of two distinct centers exceeds B and all residual coins on the opposing side are at most B. This applies if one selected center is B.

## Proof that the inspected windows cannot be fully covered

For s=7,…,16 use W=32 and for s=17,…,19 use W=64. The domain solver h4_positions.cpp is an adaptation of the earlier height-three solver. A label e at t specifies center c=t−e; equality of centers is allowed and a prohibited difference between distinct chosen centers is forbidden. Choosing a center marks every target at which its label remains available as satisfied, and filters all remaining domains against its pairwise compatibility. Newly empty unresolved domains close the branch. For a remaining small domain, any label of another target unsupported by all its alternatives may also be removed. Otherwise branch on every label at a smallest unresolved domain. These operations are exhaustive. Domains marked satisfied are bookkeeping only; they never erase the already selected center's compatibility conditions. No feasible cover exists at any of these widths. The 13 completed searches visit 292369 nodes in total.

For s=20,…,27 use height4_dual_rows.json, each row giving stage, width W, bin size d, shift, price p, denominator m, and certified coverage upper bound. Write bᵢ for the most targets coverable by any one coordinate in bin i. If kᵢ centers occur there, the original twice-per-positive-difference bound gives sum_i binom(kᵢ,2)≤K=2·#{1≤g<d: g is not prohibited}. Hence coverage is at most floor((pK+sum_i max_{u≥0}(mbᵢu−p binom(u,2)))/m), whose maximizing u may be ceil(mbᵢ/p). All eight entries are strictly below W. The original computation swept intervals [−e,W−1−e]. The independent replay enumerates every relevant left endpoint and bin boundary, evaluating coverage by binary search to obtain the same maxima. It also regenerates the residual labels by using b copies of B plus distinct lower powers rather than enumerating repeated coin tuples. Run python verify_height4.py; the replay receipt is height4_replay.json.

For s=28,…,35 use the independent publication-audit HEIGHT_FOUR_BULK.md, height4-bulk.json and check_height4_bulk.py (stored under publication-audit/ or the exported sibling audit directory). Those rows require only narrowly localized three-mask differences, within the same reserve. The height-four fixed-shift tail from s=36 requires no three-mask protection. The independently verified combined charge from s=28 on is 481660943/17179869184 times B.

Each stage charges (W+6)Q, since inspected offsets end by (W−1)Q and the transfer adds at most 7Q. An unchanged height strictly advances the stage, so none is charged twice. Starts in that case remain ≥B; if height drops the retained base ensures the new start is ≥B. Reserve 0.7B after all charges to validate every protected mask and allow any lower-height contradiction. From s=10 the summed travel is 9920963983/17179869184 B; adding the reserve gives less than 1.278B. At Q=1 a further fractional digit is impossible. This proves the corridor claim.

## Normalized first-departure span eleven

The independent rank-three catalog leaves exactly the following odd coefficients r' for r=Q₀r', B=2048Q₀:
1189,1317,1321,1355,1357,1363,1365,1429,1451,1619,1621,1685,1707,1709.
For these 14 cases, respectively take
t=29,29,27,54,53,46,45,43,90,46,45,43,86,85.
In every case wt(r'+t)=wt(t)=4. The two five-coin payments of T=A+tQ₀ are A plus the scaled binary digits of t, and B plus the scaled binary digits of r'+t. Thus the former is nonoptimal even if other denominations intervene. Deleting its least digit q=Q₀lowbit(t) yields a protected A-plus-three-digit optimum: the height-three step dimension of the remaining mask is at least seven, and its target leaves more than the necessary room. RANK_STEP at q now gives a rank-four ray from T, of normalized step dimension ten or eleven. Unused room (2A−T)/B≥401/256>1.278 contradicts the corridor result. The replay script checks the exact inequalities including the proper three-mask test. Together with the separate smaller-span catalog, this excludes every actual first departure of normalized span at most 11.

Larger spans and the exact root are not settled by this calculation.
