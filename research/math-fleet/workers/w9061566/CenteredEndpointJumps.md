# Translation of endpoint levels under an eventual cap of seven

Let \(A\subseteq\mathbb N_0\) be an asymptotic basis of order two, and suppose its ordered representation count \(R(n)\) is eventually at most seven. Give \(n\ge0\) probability \((1-u)u^n\), write \(T=(1-u)^{-1}\), and extend \(R(n)=0\) to negative integers. For an integer \(h>0\) put
\[
J_h=\mathbb P_u(\{R(n),R(n-h)\}=\{2,6\}).
\]
For every positive integer sequence \(h=o(T)\),
\[
\frac{15-\sqrt{33}}{32}\ \le\ \liminf J_h
\ \le\ \limsup J_h\ \le\ \frac{33}{64}.
\tag{1}
\]
The lower bound is approximately \(0.2892324\). If \(K=K(T)\) consists of distinct positive shifts with \(\max K=o(T)\) and \(|K|\to\infty\), then
\[
\liminf\frac1{|K|}\sum_{h\in K}J_h\ \ge\ \frac38 .
\tag{2}
\]
In particular, for each \(\epsilon>0\) there are at most \(O(\epsilon^{-2})\) shifts \(1\le h\le H(T)\) with \(J_h<3/8-\epsilon\), eventually for every \(H(T)=o(T)\). These are conditional constraints on the unrestricted problem.

## Centering the generating series before taking differences

Write \(F(z)=\sum_{a\in A}z^a\), \(\mu=\mathbb E_u R=F(u)^2/T\), \(V=\operatorname{Var}_u R\), \(r=\sqrt u\), and \(p=\mathbb P_u(R=4)\). Circle integrals are normalized. On the unit circle consider
\[
C(z)=F(rz)^2-\mu/(1-rz),\quad B=|C|/F(u),\quad H=|F(rz)|^2/F(u).
\]
The original eventual cap gives a finite global cap. The finite omissions and the diagonal \(2A\) have mass \(o(1)\), since \(F(u^2)=O(\sqrt T)\). Consequently \(R\in\{2,4,6\}\) outside mass \(o(1)\), \(\mu\ge2-o(1)\), and
\[
V=(6-\mu)(\mu-2)-4p+o(1).
\tag{3}
\]
The geometric kernel has circle \(L^1\) norm \(O(1+\log T)\), by integrating \(((1-r)^2+2r(1-\cos\theta))^{-1/2}\). Since \(F(u)\gg\sqrt T\),
\[
\int |B-H|=o(1),\qquad \int H=1,\qquad
\int B=1+o(1),\qquad \int B^2=V/\mu .
\tag{4}
\]
The last two identities and Cauchy–Schwarz give \(V\ge\mu-o(1)\). In particular every accumulation point \(m\) of \(\mu\) is in \([3,4]\), by (3).

Put \(c_h=\int B^2\cos(h\theta)\). Parseval applied to \((1-r^h z^h)C(z)\) gives
\[
\mathbb E_u[(R(n)-R(n-h))^2]=2V-2\mu c_h+o(1)
\tag{5}
\]
uniformly for \(1\le h\le H(T)=o(T)\). Indeed the centered coefficients are \(R(n)-\mu\) for nonnegative indices and zero otherwise. Centering affects the differenced coefficients only on \(n<h\), of mass \(1-u^h=o(1)\). The exact factor on the right before replacing \(r^h\) by one is \((1+r^{2h})V-2r^h\mu c_h\). By (3) and the same shift bound, a difference of magnitude two touches a fourfold level, apart from mass \(o(1)\), so
\[
16J_h\ \le\ \mathbb E_u[(R(n)-R(n-h))^2]+o(1)
\ \le\ 16J_h+8p+o(1).
\tag{6}
\]

## The one-shift bounds

For any nonnegative circle function \(U\) with \(\int U=1\), write \(s=\int U^2\), \(c=\int U^2\cos(h\theta)\). For \(0\le t<1\), Cauchy–Schwarz with weight \(|1-te^{ih\theta}|^2\) gives \((1+t^2)s-2tc\ge1-t^2\), using the integral of the Poisson kernel. If \(c\ge0\) take \(t=c/(s+1)<1\); this gives \(c\le\sqrt{s^2-1}\), which also holds when \(c<0\). Apply this to \(U=B/\int B\). Along any convergent subsequence write \(m=\lim\mu\), \(v=\lim V\), \(p_*=\lim p\). By (4)–(6),
\[
\liminf J_h\ge\bigl(v-\sqrt{v^2-m^2}-4p_*\bigr)/8 .
\tag{7}
\]
Here \(v=(6-m)(m-2)-4p_*\), and \(1\le v/m\le8-4\sqrt3<2/\sqrt3\). At fixed \(m\) the right side of (7) increases with \(p_*\), since its derivative for \(v>m\) is \((v/\sqrt{v^2-m^2}-2)/2>0\). Continuity covers \(v=m\). Thus use \(p_*=0\) and \(v_0=(6-m)(m-2)\). With \(a=(15-\sqrt{33})/4\), the quadratic
\[
m^2-2a v_0+a^2=(1+2a)m^2-16am+24a+a^2
\]
has zero discriminant and positive leading coefficient. Since \(v_0\ge m\ge3>a\), it follows that \(v_0-\sqrt{v_0^2-m^2}\ge a\). This proves the lower bound in (1).

For the upper bound, every cosine coefficient of \(H\) is nonnegative. For \(h>0\) it equals \(r^h\sum_{a,\ a+h\in A}u^a/F(u)\). Write \(e=B-1\), and \(\delta=V/\mu-1\). Equation (4) gives \(\int e^2=\delta+o(1)\) and \(\int e\cos(h\theta)\ge-o(1)\) uniformly in \(h\). Expanding \(B^2=(1+e)^2\) now gives \(c_h\ge-\delta-o(1)\). Equations (3), (5), and (6) give
\[
J_h\le (2V-\mu)/8+o(1)
\le (-2\mu^2+15\mu-24)/8+o(1)\le33/64+o(1).
\]

## Many distinct translations

For \(k=|K|\), let \(P_K=k^{-1}\sum_{h\in K}\cos(h\theta)\). Orthogonality gives \(\int P_K=0\), \(\int P_K^2=1/(2k)\), and \(|P_K|\le1\). Therefore
\[
\frac1k\sum_{h\in K} c_h=2\int eP_K+\int e^2P_K
\le \sqrt{2\max(\delta,0)/k}+\delta+o(1).
\]
The error is uniform in \(K\). Equations (5) and (6) imply
\[
\frac1k\sum_{h\in K}J_h
\ge [\mu-4p-\mu\sqrt{2\max(\delta,0)/k}]/8-o(1).
\]
From (3) and \(V\ge\mu-o(1)\), \(\mu-4p\ge(\mu-3)^2+3-o(1)\). This proves (2). For the exceptional-shift count, apply the same inequality to the family of shifts below the specified threshold, observing that \(\mu\) and \(\delta\) are bounded absolutely at late scales.

Under the same hypotheses these Abel bounds yield positive lower proportions in ordinary prefixes. For a single \(h=h(N)=o(N)\), take \(u=1-c/N\). Then the lower proportion of direct jumps among \(n<N\) is at least \(((15-\sqrt{33})/32-e^{-c})/c\) whenever this is positive. The same calculation with \(3/8\) applies to averages over growing families.

The earlier checkpoint used the uncentered second moment in the one-shift circle inequality and obtained \(11/672\). Centering preserves the leading circle \(L^1\) mass while replacing the second moment by the variance. The cap-seven scalar variance condition has antecedents in Li and Zhang, *An improvement of Konstantoulas’ density constant*, Acta Arithmetica, DOI [10.4064/aa260528-23-7](https://doi.org/10.4064/aa260528-23-7). The bounds above do not establish the failure of an eventual cap of seven.