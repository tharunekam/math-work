# A logarithmic gain away from the matching pole

Fix $0<\eta\le1$. Uniformly for integer $m,n\ge k\ge2$, $m\ge4k$, $|u|<1$ and $|1-u|\ge\eta$, put $\lambda=k^2/m$. There is an explicit $D=500/\eta^2$ for which the death-count generating polynomial obeys, for every complex $w$,
\[
 \left|\sum_{d=0}^k Q_{k,d}w^d-\exp(kq_{k,1} w)\right|
 \ \le\ \frac{2}{k}\big[(D\lambda |w|)^2+D\lambda |w|\big]e^{D\lambda |w|}.
\tag{1}
\]
Consequently, for all sufficiently large $k$, the physical matching MGF is nonzero on this part of the unit disk whenever $m\ge4D k^2/\log k$. This estimate is effective and uniform in the shorter dimension, including saturation. The [qualitative full-disk theorem](uniform-rectangle-poisson.md) also covers approaches to the pole.

Use its notation $x_j=1-a_j u$, $v_{j,d}=q_{j,d}(m/k)^d$. Write $r_j=v_{j,1}$, $r_0=0$, $T_{j,d}=1/(1+d\gamma_j)$, and $A_{j,d}=(1-d/j)T_{j,d}$. The paired-holding estimate gives $|T|\le 8/3$ and $|A|\le1$ because $m\ge4k$. Further,
\[
 |1-bu|\ge(1+b)|1-u|/2\ge\eta/2 \qquad (0\le b\le1).
\]
In particular $|x_j|\ge\eta/2$ and $|D_{j,1}|\ge3\eta/8$, where $D_{j,1}$ is the [unscaled pivot](uniform-quadratic-rectangles.md).

By (2) in the main proof, $|r_j|\le6j/(\eta k)$. Its exact one-step equation $r_j=A_{j,1}r_{j-1}+(1-A_{j,1})h_j$ has $|h_j|\le 2j/k$ and $|1-A_{j,1}|=(1-j/m)/(j|D_{j,1}|)\le 8/(3\eta j)$. With $H=40/\eta^2$ this proves $|r_j-r_{j-1}|\le H/k$ and $\max(|r_j|,|r_{j-1}|)\le Hj/k$.

For fixed $d\ge2$ put $e_{j,d}=|v_{j,d}-r_j^d|$. Substitute $r_j^d$ into the left and right sides of the un-divided degree-$d$ equation (2). Using its exact degree-one equation, the resulting difference, up to an overall sign, is
\[
 E=(1-d/j)a^d-b^d-d[(1-1/j)a-b]b^{d-1},
 \qquad a=r_{j-1},\ b=r_j.
\]
The linear difference cancels. The complex power estimate
\[
 |a^d-b^d-d(a-b)b^{d-1}|\le \tfrac12d(d-1)\max(|a|,|b|)^{d-2}|a-b|^2
\]
follows by the integral Taylor remainder on the segment. The other term in $E$ has norm at most $(d/j)(d-1)|a|\max(|a|,|b|)^{d-2}|a-b|$. We obtain
\[
 e_{j,d}\le e_{j-1,d}+\frac{6d}{\eta k}e_{j,d-1}
       +5d^2 H^d j^{d-2}/k^d.
\tag{2}
\]
At $j=d$ take the unused first error on the right to be zero, since its actual coefficient $A_{j,d}$ vanishes. At degree one the error is exactly zero.

Increasing the stage and then the degree in (2) gives
\[
 e_{j,d}\le d^2D^d j^{d-1}/k^d,\qquad 2\le d\le j.
\tag{3}
\]
Indeed $j^{d-1}-(j-1)^{d-1}\ge(d-1)j^{d-2}/4$ for $j\ge d$, by the mean value bound and $(1-1/j)^{d-2}\ge1/4$. The two inhomogeneous terms each consume at most $d^2 D^d(d-1) j^{d-2}/(8 k^d)$, using $D\ge48/\eta$ and $D\ge 7H$. All constants are independent of $d$.

Finally $\binom kd (k/m)^d=(\lambda^d/d!)\prod_{i=0}^{d-1}(1-i/k)$. For $d\le k$ the product differs from one by at most $d(d-1)/(2k)$. For $d>k$ the same upper bound dominates one, with the binomial coefficient set to zero. Together with (3) and $|r_k|\le H\le D$, this bounds the coefficientwise difference from the exponential by $2d^2(D\lambda)^d/(k\,d!)$. Summation proves (1). At $w=1$, $|\exp(kq_{k,1})|\ge e^{-D\lambda}$; if $D\lambda\le\log(k)/4$ the relative error tends to zero. The no-death reference stays nonzero in the open unit disk.
