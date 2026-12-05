# A finite obstruction for the rounded critical radius

Use the notation and the rectangle discrepancy lemma of [the fluctuation-density proof](fluctuation-density.md). Put $T=10^{18}$ and $H=\lceil\exp(2T)\rceil$. For every $S\subseteq\mathbb N_0$, at least one integer $64\le n<H$ satisfies
\[
 |r_S(n)-2\lfloor\log_2(n+1)\rfloor|
 > \left\lceil\sqrt{2\lfloor\log_2(n+1)\rfloor}\right\rceil .
\]
Consequently that particular finite search instance is infeasible. Its radius is narrower than $2\lceil\sqrt{k(n)}\rceil$, the band used by worker w59.

Write $t=e^{-T}$, $s\in[t/4,17t/4]$, $L_s=\log(1/s)$ and $c=2/\log2$. Thus $|L_s-T|\le2$. All sums run over $n\ge0$ unless another range is indicated. Set $g(n)=2\lfloor\log_2(n+1)\rfloor$ and $e(n)=r_S(n)-g(n)$.

We record explicit geometric-weight estimates. Since $e^s\ge 1+s$,
\[
 1\le S_0:=s\sum_n e^{-sn}=\frac{s}{1-e^{-s}}\le1+s\le2.
\]
The decreasing integral of $-\log u$ on $(0,1]$, and the inequality $\log u\le u$ for $u>1$, give
\[
 s\sum_n |\log(n+1)-L_s|e^{-sn}
 \le 1+s^2\sum_n(n+1)e^{-sn}=1+S_0^2\le5.
\]
Using $sL_s\le1$ and the rounding error $\log2$ in $k(n)\log2$ gives
\[
 \left|s\sum_n g(n)e^{-sn}-cT\right|\le10c.                 \tag{1}
\]

Suppose the stated band holds on the tested rows. There $e(n)^2\le g(n)+2\sqrt{g(n)}+1$. Everywhere $r_S(n)\le n+1$ and $g(n)\le2(n+1)$, so $|e(n)|\le3(n+1)$. The first 64 terms contribute at most $9s\cdot64^3<1$ to $sV(s)=s\sum_n e(n)^2e^{-sn}$. To bound the tail, use the geometric second moment and $1-e^{-s/2}\ge s/4$:
\[
 9s\sum_{n\ge H}(n+1)^2e^{-sn}
 \le 1152s^{-2}e^{-sH/2}
 \le 18432 t^{-2}e^{-1/(8t)}<1 .
\]
The last inequality follows from $e^u\ge u^3/6$ with $u=1/(8t)$. By Cauchy–Schwarz and (1) we have
\[
 sV(s)\le c(T+10)+2\sqrt{2c(T+10)}+4 \le c(T+5\sqrt T).
\]
Write $F(z)=\sum_{a\in S}z^a$, $M_s=F(e^{-s})$, and $Q_s^2=cT/s$. Since $M_s^2=\sum_n r_S(n)e^{-sn}$, another Cauchy–Schwarz bound gives
\[
 sM_s^2\ge c(T-10)-\sqrt{2c(T+5\sqrt T)}\ge c(T-5\sqrt T).
\]
Here $c>2$ and $T=10^{18}$. In particular $M_s/Q_s\ge1-5/\sqrt T$.

For completeness, $\|G\|_1\le100(T+10)^2$ for $G(z)=\sum_n g(n)z^n$ on $|z|=\rho=e^{-s/2}$. In the identity $G(z)=2\sum_{j\ge1} z^{2^j-1}/(1-z)$, the numerator sum before the factor 2 has absolute value at most $4+2L_s$. Indeed the terms through $J=\lceil\log_2(2/s)\rceil$ contribute at most $J\le2+2L_s$, and the other terms sum to at most $e^{s/2}\sum_{m\ge1} e^{-2^m}<2$. On $[-\pi,\pi]$ we have $|1-\rho e^{i\theta}|\ge\max(s/4,|\theta|/3)$, by $\sin(|\theta|/2)\ge|\theta|/\pi$. Integrating the reciprocal, splitting at $|\theta|=3s/4$, gives the asserted bound. For the specified $s,T$, it is at most $Q_s/\sqrt T$: after dividing by $Q_s/\sqrt T=\sqrt{c/s}$ this follows, for example, from $e^{T/2}\ge (T/2)^5/5!$.

Put $E=F^2-G$. The angular means at radius $\rho$ now satisfy
\[
 \|E\|_1/Q_s\ge 1-6/\sqrt T,\qquad \|E\|_2^2/Q_s^2\le 1+5/\sqrt T .
\]
For each angle $\theta$ consider $f_\theta(w)=E(\exp(-tw+i\theta))/Q_{2t}$ on the rectangle $D$ from the fluctuation-density proof. At $x=\Re w$ we have $s=2tx$ and $Q_s/Q_{2t}=x^{-1/2}$. The last two inequalities bound the angular mean of $(|f_\theta(w)|-x^{-1/2})^2$ by $17/(x\sqrt T)$. Integrating over $D$ gives an upper bound $34\log17/\sqrt T<10^{-6}$ on the mean rectangle discrepancy. Every $f_\theta$ is holomorphic on $D$, contradicting the local lemma. The argument only used the universal trivial bound on rows at and above $H$.
