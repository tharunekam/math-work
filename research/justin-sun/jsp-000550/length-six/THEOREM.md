# All repetitions of the LCM of six consecutive positive integers

**Theorem.** Exactly three pairs of distinct, equally long blocks of six consecutive positive integers have the same LCM. All three pairs overlap. In particular, the assertion of Erdős 677 holds for interval length six, with no upper bound on either starting point.

| Earlier block | Later block | Product ratio | Common LCM |
|---|---|---:|---:|
| 4–9 | 5–10 | 5/2 | 2,520 |
| 6–11 | 7–12 | 2 | 27,720 |
| 14–19 | 16–21 | 2 | 1,627,920 |

The result here concerns a single interval length. Together with the five-term theorem in [math-work PR #132](https://github.com/tharunekam/math-work/pull/132) and the previously reported cases through four, it proves disjoint non-recurrence for every 1≤k≤6. It does not constitute a solution or a prize submission for the original arbitrary-length problem.

## Proof

For the interval n+1,…,n+6 set u=2n+7, X=u² and G(T)=(T−1)(T−9)(T−25). Its product is G(X)/64. The analogous quantities for the later interval are v=2m+7 and Y=v². The total product divided by the interval LCM belongs to {12,24,60,120}; all four values occur. The kernel-checked theorem six_centered_collision_unique proves that for any m>n with equal LCMs exactly one of (a,b)=(1,2),(2,5),(1,5),(1,10) satisfies aG(Y)=bG(X). This includes overlapping blocks. SixDefectReduction.lean and its independently reproduced clean import receipts document that step.

For each r=b/a, the cubic G(Y)=rG(X) has genus one. The rational coordinate changes, their denominators on X≥100, the chosen real point at infinity, and the small finite region are verified in ARITHMETIC_INPUTS.md and separately audited in INDEPENDENT_REVIEW.md. Write l=(Y−1)/(X−1)>1. The exterior branch tends to γ=r^(1/3); the signed point at infinity, and not the additional finite point with the same l, is the point used in the integral. Its elliptic model is

    y² = x³ − 8ab x² + 5a²b² x + a²b²(9b²+32ab+9a²).

Each of the four rational groups is torsion-free of rank three; Magma supplies a proved integral basis on the displayed model. The trace of the pole from the cubic field is not divisible by three in the rational group. Good-prime order and multiplication certificates witness this separately for each curve. Thus its difference from any rational point is nontorsion, as required by the nonperiodicity argument. Exact rational height computations give the discrepancy hhat_(2O)−h_x≤6, a generator Gram lower eigenvalue >1/32, hhat(2G_i)<17 and hhat(2P_infty)<44. The affine point of a possible solution has h_x≤2 log X+log 1200. The signed real short elliptic integral v_short from the pole has |v_short|≤4/(aX)≤4/X. This follows from the rational differential on the cubic and G'(Y)≥2Y² along the exterior arc, with Y>X. Details of the polarization normalization, primitive real period, signs and direct numerical enclosures are in REAL_ELLIPTIC_LOGS.md.

Apply the explicit logarithm theorem of Gaudron to E⁵, using the doubled three point logs, doubled pole log, and one primitive real period. The integer coefficient row has a fixed coefficient −1; the trace check ensures the required nonperiodicity. ELLIPTIC_CUTOFF.md bounds all heights, norms and the distance to the graph in the theorem, obtaining log X<10^893 and all five integer coefficients less than 10^500. Actual 4,500-place real intervals, checked against separately computed 512-place quadrature, give the first integer lattices on scale 2^12000. Their minimum lengths are at least 2^2399 in every case. The resulting coefficient bounds then allow the second lattices on scale 2^280, each with minimum length at least 2^55. The saved integral transformations and leading Gram determinants check these lower bounds without trusting approximate LLL output. Thus X<10^73, and the odd positive doubled center u<10^37. Small exterior inputs before the short-arc estimate are checked separately. Neither finiteness alone nor a large point search is used in place of this proven upper bound.

For a direct independent finite endpoint, take d=gcd(u,v), p=v/d, q=u/d. Both p and q and d are odd. With G(u²)=u⁶−35u⁴+259u²−225, the integer d² divides 225(b−a), by reducing the product equation modulo d². Monotonicity gives 1<v/u<2. The divided equation yields |(v/u)⁶−r|<(560+2590/49+2025/2401)/u² for u≥7, so |v/u−r^(1/6)|<110/u². Each sixth root is bracketed by exact integer sixth powers. A dyadic Farey enumeration then lists every possible reduced direction below the proved bound before checking all positive odd d with d² dividing the stated small integer. There are 7,993, 7,999, 8,111 and 8,018 such directions in the order r=2,5,10,5/2. The second enumeration uses continued fractions, an integer determinant strip, an independent map and exact original LCMs. It tests 42,695 products and finds the same three doubled-center pairs.

The only possible (u,v) are (17,19),(33,37) at r=2, and (13,15) at r=5/2. Both other ratios give no positive pair. Substitution into the original LCM yields the table; all gaps in doubled centers are less than 12, so none represents disjoint blocks. Equivalently, among sixth binomial coefficients with indices N>M≥6, the only ratio-2 index pairs (N,M) are (12,11),(21,19); the only ratio-5/2 pair is (10,9); there are none of ratio 5 or 10.

## Verification and scope

The six-term Lean reduction and its seven named theorems were kernel-checked with the pinned Lean 4.33.1 environment and rebuilt cleanly together with their local imports. The remaining proof uses written arithmetic geometry, Magma, certified real integration, and exact integer programs. It is not represented as an end-to-end Lean theorem. The paired case arithmetic, both interval precisions, eight lattices and both terminal enumerations are in the reproduction archive with exact hashes and receipts. Fixed-length non-recurrence does not imply induction in k: removing endpoints can destroy equality of LCMs, as illustrated in INDUCTION_OBSTRUCTION.md.

Primary sources: [Formal Conjectures target](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean); [Gaudron's quantitative theorem](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf); [Pazuki's height comparison](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf); [Danesh and Bianchetti's earlier cases](https://doi.org/10.14445/22315373/IJMTT-V72I9P101).
