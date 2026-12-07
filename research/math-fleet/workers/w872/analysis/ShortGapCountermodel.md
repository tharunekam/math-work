# Prescribed short gaps between Bose triple sums

Let \(P_A(t)\) count ordered pairs \((U,V)\) of disjoint three-element subsets of \(A\) with \(\sum U-\sum V=t\). For the canonical integer representatives \(A_q\subset[0,M-1]\) of a cubic Bose–Chowla set, \(M=q^3-1\), every prescribed positive integer sequence \(h_q=o(M)\) satisfies
\[
 \frac{P_{A_q}(j h_q)}{M}\longrightarrow \frac{11}{720}
\]
for every fixed positive integer \(j\), as \(q\to\infty\) through prime powers. The same conclusion holds simultaneously for any fixed finite collection of such gaps. There is a corresponding count for realizing all the gaps at the same starting triple sum.

## A fixed number of simultaneous offsets

Fix \(d\ge2\), \(0<\alpha\le1\), and pairwise distinct integer offsets \(t_{0,q}=0,t_{1,q},\ldots,t_{d-1,q}\) with \(\max_i|t_{i,q}|=o(M)\). Count ordered rows \((U_0,\ldots,U_{d-1})\) of unordered three-element subsets of \(A_q\cap[0,\alpha M]\), requiring all \(3d\) labels to be distinct and \(\sum U_i-\sum U_0=t_{i,q}\) as integers. If \(f_3=1_{[0,1]}^{*3}\) is the three-uniform sum density, this count equals
\[
 \left(\frac{\alpha^{2d+1}}{6^d}\int_0^3 f_3(s)^d\,ds+o(1)\right)M .
\]
The error tends to zero for every such sequence of offsets. Equivalently, it is uniform over distinct offsets of size at most \(\delta_q M\) for each prescribed \(\delta_q\to0\), with \(d,\alpha\) fixed.

Write the old labels as \(\log_g(\theta-x)\) in \([0,M-1]\). First impose the shifts modulo \(M\) by taking ordered splittings of the cubic response polynomials with multipliers \(g^{t_{i,q}}\). These are distinct for large \(q\). Divide the ordered ensemble measure by \(q^3\). Its limiting law consists of three independent uniform source heights and two independent uniform free heights in each response, jointly independent of the source. To see the uniformity in the varying shifts, use the fixed-list mixing estimate developed in the [odd-characteristic pencil calculation](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_ALL_FIXED_QUOTIENTS.md), its [characteristic-two companion](../../w34/runs/20261204-erdos241/RESEARCH_BOSE_SIMULTANEOUS_CHAR_TWO.md), and the [fixed-list extraction](BosePeriodicRounding.md#fixed-shifts-in-the-splitting-ensemble). The W34 manuscripts state their main results for a fixed-order subgroup. The private-branch and character estimates used here depend only on the number of distinct multipliers. In particular their \(O_d(q^{-1/4})\) normalized error for bounded source weights and free response characters is uniform in the field coefficients, multiplier choices and character orders. This allows the present lists to vary with \(q\). Applying the estimates to fixed Fourier modes and using unmarked Bose height equidistribution gives the stated law.

Condition on the source total \(s\). If \(y_1,y_2\) are a response's free heights, its last height on the circle is forced to be \(\{s+t_{i,q}/M-y_1-y_2\}\). The required ordinary integer difference holds precisely on the branch
\[
 y_1,y_2\in[0,\alpha],\qquad
 s+t_{i,q}/M-y_1-y_2\in[0,\alpha]
\]
with the usual half-open representative convention at \(1\). The limiting branch boundaries have measure zero. The small shifts of these boundaries therefore do not affect the limit, by sandwiching in fixed-width neighborhoods and then shrinking their widths. The allowed free-pair area tends to \(f_{3,\alpha}(s)=1_{[0,\alpha]}^{*3}(s)\). The source total, with its three heights restricted, has this same unnormalized density. Independence of the free pairs now gives volume \(\int f_{3,\alpha}(s)^d ds=\alpha^{2d+1}\int f_3(s)^d ds\).

Coincidence of any two of the \(3d\) heights is a proper affine hyperplane in the \(2d+1\) free coordinates on these branches, even when the normalized offsets all tend to zero. Removing repeated labels costs \(o(q^3)\) tuples. Each remaining ordered list of subsets has \(6^d\) orderings within its rows. Finally \(q^3/M\to1\). For \(d=2\), the integral is the central density of six uniforms and equals \((3^5-6\cdot2^5+15)/5!=11/20\).

Each old label occurs in at most \(d\binom{q-1}{2}\) of these patterns. Choose its row and its two partners. Every other row is then determined, if it exists, by its triple sum modulo \(M\) and cyclic \(B_3\). Greedy selection supplies \(\Omega_{\alpha,d}(q)\) patterns whose entire \(3d\)-label supports are mutually disjoint.

## What the numerical gap bound alone admits above one

Fix \(1<\lambda\le2\) and put \(\alpha=\sqrt{\lambda/2}\). Keep the old Bose marks in \([0,\alpha M]\). There is at most one old pair of positive difference \(1\), since \(B_2\) makes each positive difference unique. Delete one endpoint if this pair occurs. Divide all retained marks by two and translate by one to obtain a unit-separated half-integer \(B_3\) set \(B_q\subset[1,N_q]\), where \(N_q=1+\lceil\alpha M/2\rceil\). Bose height equidistribution gives \((\alpha+o(1))q\) retained marks. For every fixed sufficiently small \(\epsilon>0\), both \([0,\epsilon M]\) and \([(\alpha-\epsilon)M,\alpha M]\) contain \((\epsilon+o(1))q\) old marks, so the deletion leaves both ends populated. Hence \(\operatorname{diam}(B_q)/N_q\to1\), and \(|B_q|^3/N_q\to 2\alpha^2=\lambda\) for the actual span as well.

For every prescribed positive integer \(h_q=o(N_q)\), the gap \(jh_q\) corresponds to original gap \(2jh_q\). The one erased label costs \(O_j(q^2)\) pairs by the incidence bound above. Therefore
\[
 \frac{P_{B_q}(jh_q)}{N_q}
 \longrightarrow \frac{2\alpha^4\,11}{720}
 =\frac{11\lambda^2}{1440}.
\]
For every fixed \(k\ge2\), the weighted count normalized by \(N_q\) tends to \(11\lambda^2 k(k-1)/2880\). It exceeds the necessary lower bound \((\sqrt{kc\lambda/2}-1)_+^2/(9c)\) from the [short-gap inequality](NearCriticalTripleGaps.md), where \(c\) is the infimum of squared autoconvolution norms of unit-interval probability densities. Indeed \((\sqrt{x}-1)_+^2\le x^2/16\) for \(x\ge0\), and the uniform density gives \(c\le2/3\). The proposed lower bound is at most \(k^2 c\lambda^2/576\), while the actual limit is at least \(11k^2\lambda^2/5760\). The simultaneous-pattern and disjoint-packing conclusions also persist under this contraction, using twice the prescribed integer offsets before contraction.

The missing hypothesis is the unit lattice for derived sums. The cut Bose family still has a positive leading count at **old gap one** after the one deletion, so some triple sums in \(B_q\) are exactly one half apart. Thus the numerical gap bounds and unit separation of the original marks admit this countermodel; the integer \(B_3\) upper bound remains open.

## Finite integer counts

The columns count disjoint triples at the three indicated positive gaps in the canonical representatives generated by the [finite verifier](../turnpike/verify_short_gap_counts.py). It checks all cyclic triple sums including repetitions before counting the integer gaps.

| Field size | Gap 1 | Gap 2 | Gap 3 |
|---:|---:|---:|---:|
| 19 | 44 | 39 | 52 |
| 31 | 228 | 267 | 240 |
| 43 | 915 | 859 | 924 |
| 61 | 2,695 | 2,732 | 2,770 |
