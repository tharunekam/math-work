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

## How many small distances must remain available?

Fix real numbers $1\le a<b<2$, $d\ge0$ and $c>0$. For an integer $L\ge2$ put $H=2^L$, $s=\lceil aL\rceil$ and $t=\lfloor bL\rfloor-1$. Choose a finite set $S_L\subseteq[1,N_L]\cap\mathbb Z$ with $N_L\ge 2^{t+1}-1$. Row $i$ consists of its points in $[2^i,2^{i+1})$, for $i\ge0$. Suppose every positive difference of two points in one row identifies its ordered pair among all such pairs. Write $A(x)=|S_L\cap[1,x]|$. At the integer cutoffs under consideration assume

$$A(x)\ge c\frac{\sqrt{x}}{(\log_2 x)^{d/2}}.$$

A common threshold $K\ge2$ with this bound for $K\le x\le N_L$ suffices. The proof uses it only at the indicated right endpoints of dyadic rows. The same result holds for the denominator $(1+\lfloor\log_2 x\rfloor)^{d/2}$, the convention in R1.

Let $D_L$ be the set of integers $1\le\delta<H$ realized by two points in the same row $i$ for some $s\le i\le t$. For any sequence of such witnesses with $L\to\infty$,

$$
\liminf_{L\to\infty}\frac{|D_L|}{H L^{1-d}}
\ \ge\ C(a,b,c,d)
:= c^2(1-2^{-1/2})^2\int_a^b u^{-d}\,du.
$$

For $d=1$ the integral is $\ln(b/a)$. For $d\ne1$ it is $(b^{1-d}-a^{1-d})/(1-d)$. In particular, at least $\tfrac12 C(a,b,c,d)H L^{1-d}$ distances below $H$ must still be available after rows $0,\ldots,s-1$ for every sufficiently large $L$. A distance used in those earlier rows cannot be one of the distinct distances in $D_L$. The witnesses may change with $L$, and the constants and sufficiently-large threshold depend only on $a,b,c,d,K$.

**Prefix contribution.** Let $n_i$ be the size of row $i$. Its positive differences belong to $[1,2^i-1]$, so $n_i(n_i-1)/2\le2^i-1$. In particular $n_i\le(1+\sqrt2)2^{i/2}$. Summing this geometric bound gives

$$A(2^k-1)=\sum_{i<k}n_i\le6\,2^{k/2}.$$

Trim the first rows of the band by putting $s_0=s+\lceil\log_2 L\rceil$. Put $J=\lceil(d+2)\log_2 L\rceil$. For $s_0+J\le j\le t$, use the density bound at $x=2^{j+1}-1$, where $\log_2 x\le j+1$ and $1+\lfloor\log_2 x\rfloor=j+1$. Subtract the count up to $2^{s_0}-1$ and divide by $2^{j/2}$. This gives

$$
y_j:=\sum_{i=s_0}^j 2^{-j/2}n_i
\ \ge\ v_j:=
\frac{c\sqrt{2-2^{-j}}}{(j+1)^{d/2}}-6\,2^{(s_0-j)/2}.
$$

The last term is at most $6L^{-(d+2)/2}$. Thus $y_j\ge(\sqrt2 c-o(1))(j+1)^{-d/2}$ uniformly for these $j$.

**Energy of the rows.** Put $q=2^{-1/2}$ and $f_i=2^{-i/2}n_i$. Then $y_j=\sum_{i=s_0}^j q^{j-i}f_i$. By Cauchy–Schwarz,

$$y_j^2\le\frac{1}{1-q}\sum_{i=s_0}^j q^{j-i}f_i^2.$$

Summing in $j$ and bounding the second geometric series by $1/(1-q)$ yields
$\sum_{i=s_0}^t n_i^2/2^i\ge(1-q)^2\sum_{j=s_0+J}^t (v_j)_+^2$, where $v_+=\max(v,0)$. The discarded endpoints cover $O(\log L)$ row indices. The remaining sum of $(j+1)^{-d}$ equals $(\int_a^b u^{-d}\,du+o(1))L^{1-d}$ by Riemann summation.

**Distances below $H$.** Slide a window of $H$ consecutive integer sites across one row. If $w_z$ counts its row points in the window starting at $z$, the $2^i+H-1$ possible starts have $\sum_z w_z=Hn_i$. Each pair of row points at positive distance $\delta<H$ belongs to exactly $H-\delta$ windows. Consequently Cauchy–Schwarz and the global distinctness of the within-row differences give

$$
H^2\sum_{i=s_0}^t\frac{n_i^2}{2^i+H-1}
\ \le\ H\sum_{i=s_0}^t n_i+2H|D_L|.
$$

Since $i\ge s_0$, one has $H/2^i\le1/L$, including when $a=1$. For $s_0+J\le t$, the preceding estimates give the following finite bound whenever the specified cutoffs meet the density hypothesis.

$$
|D_L|\ \ge\
\frac{H(1-q)^2}{2(1+H/2^{s_0})}
       \sum_{j=s_0+J}^t (v_j)_+^2
       -3\,2^{(t+1)/2}.
$$

The subtracted term is $O(H^{b/2})=o(H L^{1-d})$, which proves the stated constant. For $d<1$ the bound contradicts $|D_L|\le H-1$ at large $L$. At $d=1$ it specifies a positive fraction of the available distances, and at $d>1$ it gives the stated decaying fraction.

For the endpoint $b=2$, take $t'=2L-1-\lceil(2d+4)\log_2 L\rceil$ in the lower estimate. Then $2^{(t'+1)/2}\le H L^{-(d+2)}$, while $t'/L\to2$, so the integral extends to $2$.

For the parameters of the W876 finite witnesses, take $d=2$, $c=1$, $a=1$ and $b=2$. The resulting lower coefficient of $H/\log_2 H$ is $(1-1/\sqrt{2})^2/2$, approximately $0.0428932$. This is a necessary reserve for extending such witnesses to arbitrarily large horizons.
