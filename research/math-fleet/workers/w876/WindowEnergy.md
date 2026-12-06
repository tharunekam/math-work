# Short differences bound the critical density of dyadic rows

Let \(B_j\subseteq[2^j,2^{j+1})\cap\mathbb Z\) be rows whose positive internal differences identify their ordered endpoints across all rows. Write \(A(x)=|[1,x]\cap\bigcup_j B_j|\). With natural logarithms,
\[
  \liminf_{x\to\infty} A(x)\sqrt{\log x/x}\ \le\ \frac{2}{\sqrt{\log 2}}.
\]
This conclusion also applies to the R1 packing condition before the integer encoding. Row sizes may oscillate. The argument yields the same upper bound on any constant achieved uniformly across all sufficiently large cutoffs at arbitrarily large finite horizons.

For globally Sidon sets, the finiteness of the critical liminf is classical. Ruzsa's historical survey credits Stöhr for the logarithmic estimate. Balog's notes present the Erdős bound by partitioning into intervals and counting short differences. We use that interval-counting method for the weaker family of rows in R1. We make no optimality claim for the constant. [Ruzsa's survey](https://doi.org/10.1112/jlms.70702) [Balog, Theorem 2.5](https://www.renyi.hu/~balog/ACcourse/LectureNotes.pdf#page=15)

The canonical Lean proof of the separate `liminf_le` variant already uses a sliding-window second moment and dyadic summation by parts for a globally Sidon set, obtaining the admissible constant 100. The estimate here tracks the triangular weights and the errors from restricting to subcells of the original R1 rows. [Canonical variant proof](https://github.com/lefttosolve2/open-math-agents/blob/1181076fe6f46b5e3ded087f4527b7d5d620acd8/proofs/Erdos1191.erdos_1191.variants.liminf_le.lean)

## A finite inequality

Let row \(i\) have \(b_i\) marks in an interval of \(N_i\ge1\) integer sites. Fix an integer \(H\ge1\). Assume each positive distance smaller than \(H\) occurs in at most one internal pair in the whole family. Then
\[
 \sum_i \frac{b_i^2}{N_i+H-1}\ \le\ \frac{H-1}{H}+\frac{\sum_i b_i}{H}.
\]
In row \(i\) let \(n_i(t)=|B_i\cap[t,t+H)|\). At most \(N_i+H-1\) starts have nonzero occupancy and \(\sum_t n_i(t)=Hb_i\). The two marks of a pair at distance \(0<d<H\) share exactly \(H-d\) windows. Summing squares over integer starts therefore gives
\[
 H^2\sum_i\frac{b_i^2}{N_i+H-1}
 \ \le\ \sum_{i,t}n_i(t)^2
 \ =\ H\sum_i b_i+2\sum_{0<d<H}(H-d)r(d)
 \ \le\ H\sum_i b_i+H(H-1),
\]
where \(r(d)\in\{0,1\}\) counts internal pairs at distance \(d\). The first inequality is Cauchy–Schwarz applied separately to each row. Splitting any row into disjoint subrows preserves the hypothesis.

## Irregular counts at the critical exponent

Write \(P(x)=|[1,x)\cap\bigcup_j B_j|\) and \(g(x)=\sqrt{x/\log x}\). The inclusive count differs by at most one. To bound the liminf take any \(C>0\) strictly below it, so \(P(x)\ge Cg(x)\) at all sufficiently large integer cutoffs. Each row in an interval of length \(n\) has size at most \(1+\sqrt{2n}\), since its distinct positive differences give \(\binom b2\le n-1\). Summing the dyadic bounds gives \(P(x)=O(\sqrt x)\) with a universal constant.

Take \(X=2^m\), \(H=\lceil\sqrt X\log X\rceil\), and let \(L\) be the least power of two at least \(\sqrt X(\log X)^2\). For large \(m\), \(L\) divides \(X\). The consecutive cells of width \(L\) from \(L\) to \(X\) lie within the original dyadic rows, since every intervening power of two is a multiple of \(L\). For their sizes \(b_i\), the finite inequality gives
\[
 \sum_i b_i^2/L\ \le\ (1+(H-1)/L)
       \big((H-1)/H+P(X)/H\big)\ =\ 1+o(1)
\]
as an upper bound.

Let \(x_0=L<x_1<\cdots<x_n=X\) be the cell boundaries and put \(s_i=(g(x_i)-g(x_{i-1}))/L\). These slopes are positive and decreasing for large \(L\). In fact
\[
 g'(x)=\frac{1-1/\log x}{2\sqrt{x\log x}},\qquad
 g''(x)=\frac{g(x)}{4x^2}\big(-1+3/(\log x)^2\big).
\]
For \(u_i=P(x_i)-Cg(x_i)\ge0\), summation by parts gives
\[
 \sum_{i=1}^n s_i(u_i-u_{i-1})
 =s_nu_n-s_1u_0+\sum_{i=1}^{n-1}(s_i-s_{i+1})u_i
 \ge -s_1P(L).
\]
Since \(b_i=P(x_i)-P(x_{i-1})\), expanding the squares \((b_i-CLs_i)^2\ge0\) now gives
\[
 \sum_i b_i^2/L\ \ge\ C^2\sum_i Ls_i^2-2Cs_1P(L).
\]
The endpoint error tends to zero because \(s_1\le g'(L)\) and \(P(L)=O(\sqrt L)\). This accounts for any excess marks accumulated before the first cell.

The squared secant slope lies between the two endpoint values of \(g'^2\). The left and right Riemann sums differ by at most \(L g'(L)^2=O(1/\log L)\). Consequently
\[
 \sum_i Ls_i^2
 =\int_L^X g'(x)^2\,dx+o(1)
 =\tfrac14\log\frac{\log X}{\log L}+o(1)
 \longrightarrow \tfrac14\log 2,
\]
since \(\log L=\frac12\log X+O(\log\log X)\). Comparing the energy bounds gives \(C^2\log 2/4\le1\). The argument is uniform in the rows. Finite witnesses available at arbitrary large horizons can first be restricted to the largest contained dyadic cutoff.

The estimate bounds the critical constant at exponent \(1/2\), and allows a positive critical liminf below that bound. It gives no obstruction at larger logarithmic exponents.

## What saturation would require

Suppose the critical liminf equals \(C_*=2/\sqrt{\log 2}\). Let \(C_X\) be the minimum of \(P(x_i)/g(x_i)\) over the cell boundaries above. Then \(C_X\to C_*\). Indeed \(\liminf C_X\ge C_*\); applying the same inequalities first with \(C=\min(C_X,C_*+1)\) gives \(\limsup C_X\le C_*\). The truncation keeps the endpoint error uniform. Applying summation by parts with these minima shows
\[
 \sum_i\frac{(b_i-C_X Ls_i)^2}{L}=o(1).
\]
The window calculation must also use almost all its weighted short-distance budget. More precisely, if \(r_X(d)\) indicates that distance \(d\) occurs inside one selected cell, then
\[
 \frac{2}{H^2}\sum_{d=1}^{H-1}(H-d)(1-r_X(d))\longrightarrow0 .
\]
To see this, the lower bound for \(\sum b_i^2/L\) tends to one. Cauchy–Schwarz then forces \(\sum_{i,t} n_i(t)^2/H^2\ge (L/(L+H-1))\sum_i b_i^2/L\to1\) as a lower bound. Its diagonal contribution \(\sum b_i/H\) vanishes. In particular, for each fixed \(0<\theta<1\), all but \(o(H)\) of the positive integers up to \(\theta H\) must be represented inside a selected cell. This is a necessary condition for reaching the displayed constant.

## Exact finite checks

Run `python3 WindowEnergy.py` to exhaust two small rows at eight window lengths. The checker verifies 671 admissible cases and detects all 353 short-distance collisions. It evaluates window occupancy by an event sweep and independently counts every positive internal difference below \(H\). The optional command `python3 WindowEnergy.py --witness extended.json` accepts the coordinate file generated in `Construction.md`. On the 5,432-mark certificate, at \(H=16,384\) the checker finds 477 distinct short internal differences and total squared window occupancy 97,125,164.
