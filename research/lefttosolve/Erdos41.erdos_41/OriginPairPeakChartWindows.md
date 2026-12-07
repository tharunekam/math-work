# Pair-sum observations at a fixed origin and at moving centres

Let A be an ordinary B₃ set of nonnegative integers, S=A+A with double sites allowed, and N(H)=|A∩[0,H]|. These three statements give different finite information about the radius game and the physical chart test.

## Exact decoding at the origin

Observe only S∩[0,H]. If it is empty, it has seen no site with 2a≤H. Otherwise the least site a₀ is half the least observed sum. Start the recovered set B at {a₀}. While there is an observed value outside B+B, take the least such value s and adjoin s−a₀. The result is exactly A∩[0,H−a₀].

In fact, if the increasing recovered prefix has next site a, the smallest sum using an unrecovered site is a₀+a. By Sidonicity it cannot coincide with a recovered pair sum. Thus it is the next step precisely when a₀+a≤H. The sorted input works in a single left-to-right scan with a table of covered sums. When the prefix is complete, every difference and its two original site endpoints are available. At radius U one noiseless physical observation through U+a₀ certifies every gap inside [0,U]. No parametric chart hypothesis is needed.

## Detection from a single noisy window of comparable size

Define R_H(d)=|{s:s,s+d∈S∩[0,H]}| for d>0, and M(H)=max R_H(d). The exact counting formula is in ExactUnmarkedPairPeak.md. A native shift with upper endpoint v has R_H(d)=N(H−v). For a nonnative shift, 3R_H(d)≤2M(H)+3. These apply with censoring at this one physical cutoff.

Suppose U≥1, N(U)≥c U^(1/3), and N(U)≥100. Increasing finite integer B₃ prefixes satisfy N(h)≤3 h^(1/3) for h≥1: binom(N(h)+2,3)≤3h+1. Choose an integer K≥2 so that (5/4)^(K−1)c>3K^(1/3). Some H=jU for 2≤j≤K satisfies N(H−U)≥4N(H)/5. Otherwise the successive ratios N(jU)/N((j−1)U) would all exceed 5/4, violating the universal upper bound at KU. The grid includes H≥2U, and a₁≤U, so M(H)≥N(U). At that same H every native shift with upper endpoint ≤U has R_H(d)≥4M(H)/5 at once.

For any observed set S′ differing from S∩[0,H] in e entries, every overlap and the maximum change by at most 2e. If e≤M(H)/100, take exactly the positive shifts d satisfying 4R′_H(d)>3M′(H). All native shifts with upper endpoint ≤U pass, and every passing shift is genuinely native in A. Indeed each desired shift has R′−3M′/4≥M/20−7e/2>0. A nonnative shift has R′−3M′/4≤1−M/12+7e/2<0. This last rejection holds at any cutoff with M≥100 and the same error allowance, so one can take the union over a list of tested cutoffs if the horizon satisfying slow growth is unknown. The one-cut guarantee allows e=Ω_c(U^(1/3)) errors with a sufficiently small prefactor.

Apply PhysicalSidonProjectionSlices.md or PhysicalChartEndpointMoment.md with U=q³. A positive-lower-density candidate has Ω(q²) distinct actual early differences outside the tested chart allowance, under the chart hypotheses in those files. All Ω(q²) appear at a *single* cutoff H≤K(c)q³ above the strict three-quarter threshold in the observed, possibly corrupted pair-sum support. Thus finding only o(q²) passing tested shifts at **each** of these K−1 cutoffs along an unbounded sequence contradicts the candidate. A lower density constant is required only to fix a finite list length and the tolerated error. To state the contrapositive without prior c, test every fixed K on the sequence, with e=o(q) uniformly for each such list.

## Arbitrary interpolation at a moving centre

There is no analogue of signed-shift detection for a partial pair-sum window centred far from the physical origin, even with exact observations. For any integer L≥0, finite T={t₁,…,t_k}⊂[−L,L], distance G≥0, choose M>6L+G+1 and c_i=M·8^i, beginning with i=0. Choose y larger than every c_i+L+G. Set

    C = {y−c_i, y+c_i+t_i : 1≤i≤k},

using matching indices in this display. Then C is an ordinary B₃ subset of the nonnegative integers, every two distinct sites of C have distance greater than G, there are no sites within G of y, and

    (C+C)∩[2y−L,2y+L] = 2y+T.

To check B₃, subtract three copies of y from either triple. On equating the sums of the signed markers, the fine offsets from all t_i differ by at most 6L<M. The marker sums, multiples of M, must be equal. Their per-index signed coefficients agree because a base-8 integer relation with coefficients in [−6,6] has zero lowest coefficient modulo 8 and hence every coefficient zero. After cancelling common sites, each surviving index on a side must occur as the whole complementary pair. A triple has room for at most one such pair. Equal residual lengths give one pair on each side or empty lists, and the t_i distinguish the pairs. For a two-site sum in the observed window the signed marker coefficients must likewise all vanish, since any nonzero coarse part has size ≥M and the fine sum has size ≤2L. Thus exactly one complementary pair was used. The site and gap claims follow since all individual signed markers and all pairwise differences between different signed markers have absolute value ≥M. For empty T take C empty; an isolated remote site can be added instead.

By choosing T equal to the centred observed support of any finite dense example, one can reproduce its *entire pattern across all nested smaller pair-sum windows* without a single original site near the new centre and even without one native gap of size ≤G anywhere. Consequently translated local unmarked observations alone cannot decide membership of the particular centre in any radius game's dense-centre set. The positive nonnegative-origin prefix and its full censored observation are essential to the reconstruction argument. This does not disprove game decay; the equivalence in ZeroSumGameOnRadii.md is compatible with both conclusions.

## Verification

checks/verify_origin_pair_peak_windows.js checks the noiseless decoder at 3,483 cutoffs on 177 true ordinary parents. It checks 129,496 shift/cutoff pairs, 1,732 certifying high-overlap outputs, and 1,246 simultaneous-prefix tests. It interpolates all 2,048 possible supports on eleven consecutive observed integers, and separately the full pair-sum pattern of a six-site dense parent. The companion JSON is exact finite computational evidence. The infinite consequence uses the quantified physical chart result as cited above.
