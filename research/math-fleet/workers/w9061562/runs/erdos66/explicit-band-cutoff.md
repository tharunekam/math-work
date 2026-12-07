# An explicit horizon for the fixed dyadic band

Let $A\subseteq\{0,\ldots,H\}$, and let $r_A(n)$ count ordered pairs $(a,b)\in A^2$ with $a+b=n$. Write $t_n=\lfloor\log_2(n+1)\rfloor$. For every integer $H\geq\exp(10^{40})$, there is an $n\leq H$ with

$$
 |r_A(n)-t_n|>\lceil\sqrt{t_n}\rceil+4.
$$

Membership above $H$ cannot affect any of the counts in the conclusion. The threshold is an explicit upper bound on possible horizons. The best certified feasible horizon on this branch is 9,864 at the date of this calculation. The gap between these two bounds remains open. The estimate concerns the fixed square-root envelope. The Erdős 66 root allows $o(\log n)$ deviations.

## Finite radial estimates

Suppose such a prefix is feasible. Take $A$ empty beyond $H$. Put
$$
 c=1/\log 2,\quad L_n=\log(n+1),\quad e_n=r_A(n)-cL_n,\quad
 N=\sqrt H,\quad \ell=\log N\geq 5\cdot 10^{39}.
$$
The floor, ceiling, and four give $|e_n|\leq\sqrt{cL_n}+6$ for $0\leq n\leq H$. For $n>H$, the ordered-pair bound $r_A(n)\leq n+1$ and $cL_n\leq 2(n+1)$ imply that both $|e_n|$ and $e_n^2$ are at most $9(n+1)^2$.

For $1/2\leq s\leq3/2$, set $r=\exp(-s/N)$, $m=N/(2s)$, $x=r^2=\exp(-1/m)$, and $Z=(1-x)^{-1}$. Then $N/3\leq m\leq N$ and $m\leq Z\leq m+1$, by $1-e^{-u}\leq u$ and $e^u\geq1+u$. For $n>H=N^2$, we have $x^n\leq e^{-N/2}e^{-n/(2N)}$. The identity $\sum_{n\geq0}(n+1)^2y^n=(1+y)/(1-y)^3$ therefore bounds each of the tails of $\sum |e_n|x^n$ and $\sum e_n^2x^n$ by
$$
 18(2N+1)^3e^{-N/2}\leq 486N^3e^{-N/2}<1.
$$
The last expression decreases for $N\geq100$ and is already smaller than one there.

Define $B=\sum_{n\geq0}L_n x^n$. Under the probabilities $x^n/Z$, the mean of $n+1$ is $Z$. Jensen's inequality gives $B/Z\leq\log Z\leq\ell+1$. For the opposite estimate, discard the positive terms in $\log((n+1)/m)$, and bound $x^n$ above by one in its negative terms. The decreasing function $\log(m/t)$ has integral $m$ on $(0,m)$, so
$$
 B/Z\geq \log m-Z^{-1}\sum_{1\leq k\leq m}\log(m/k)
       \geq \log m-m/Z\geq\ell-3.
$$

Let $F(z)=\sum_{a\in A}z^a$, $G(z)=c\sum_{n\geq0}L_nz^n$, $E=F^2-G$, and $S=F(x)$. Cauchy–Schwarz gives $\sum \sqrt{L_n}\,x^n\leq\sqrt{ZB}$. The prefix and tail bounds now yield
$$
 |S^2-cB|\leq\sqrt{cZB}+6Z+1,\qquad
 Q:=\sum e_n^2x^n\leq cB+12\sqrt{c ZB}+36Z+1.
$$
Upon dividing by $c\ell Z$, using $c>1$, $Z\geq1$, we get
$$
 \left|S^2/(c\ell Z)-1\right|\leq3/\sqrt\ell,\qquad
 Q/(c\ell Z)\leq1+20/\sqrt\ell.
$$
Indeed the errors are bounded respectively by
$(3+\sqrt{\ell+1}+7)/\ell$ and
$(1+12\sqrt{\ell+1}+37)/\ell$, which give the displayed inequalities already for $\ell\geq10^4$. Consequently
$$
 Q/S^2\leq\frac{1+20/\sqrt\ell}{1-3/\sqrt\ell}
          \leq 1+30/\sqrt\ell,\qquad
 \left|S/\sqrt{c\ell m}-1\right|\leq4/\sqrt\ell.
$$
For the second inequality use $1\leq Z/m\leq1+3/N$, multiply the bound on $S^2/(c\ell Z)$ by $Z/m$, and use $|\sqrt v-1|\leq|v-1|$ for $v\geq0$. In particular $S\geq\sqrt{N\ell}/4>0$.

## Circle errors and the disk estimate

Use normalized angle measure $dt/(2\pi)$ on $[-\pi,\pi]$, and subscripts $r$ for restriction to the circle of radius $r$. Summing the first differences $L_n-L_{n-1}=\log(1+1/n)\leq1/n$ gives
$$
 |(1-z)G(z)|\leq c\log(1/(1-r)) \qquad(|z|=r).
$$
Here $r\geq1/2$. The identity $|1-re^{it}|^2=(1-r)^2+4r\sin^2(t/2)$ and $\sin(|t|/2)\geq|t|/\pi$ give $|1-re^{it}|\geq\max(1-r,|t|/\pi)$. Integrating the reciprocal with split at $\pi(1-r)$ bounds its mean by $1+\log(1/(1-r))$. As $(1-r)^{-1}\leq 1+N/s\leq3N$, we obtain
$$
 \|G_r\|_1\leq 2(\ell+2)(\ell+3)\leq4\ell^2,\qquad
 \gamma:=\|G_r\|_1/S\leq16\ell^{3/2}e^{-\ell/2}\leq\ell^{-1/2}.
$$
The last inequality follows from $e^{\ell/2}\geq16\ell^2$ for $\ell\geq100$.

Parseval gives $\|F_r^2\|_1=F(r^2)=S$, since the coefficients of $F$ are zero or one. It also gives $\|E_r\|_2^2=Q$. Put $Y=|E_r|/S$. The reverse triangle inequality gives $\mathbb{E}Y\geq1-\gamma$. Expanding a square gives
$$
 \mathbb{E}(Y-1)^2=Q/S^2-2\mathbb{E}Y+1\leq32/\sqrt\ell.
$$
The pointwise inequality $\big||F_r|^2-|E_r|\big|\leq |G_r|$ and Cauchy–Schwarz imply
$$
 \mathbb{E}\left|\frac{|F_r|^2}{S}-1\right|
       \leq\gamma+\sqrt{32}\,\ell^{-1/4}
       \leq7\ell^{-1/4}.
$$
All the bounds above hold for every $s\in[1/2,3/2]$.

Let $D=\{z:|z-1|<1/2\}$, with normalized area $\mu$, and put $w(z)=(\mathrm{Re}\,z)^{-1/2}$, $C_N=\sqrt{cN\ell/2}$. For each real $\theta$, the function $f_\theta(z)=F(e^{-z/N}e^{i\theta})/\sqrt{C_N}$ is holomorphic on $D$. With $s=\mathrm{Re}\,z$, one has $S/C_N=w(z) S/\sqrt{c\ell m}$. Thus $S/C_N\leq2$ and $|S/C_N-w(z)|\leq 4\sqrt2/\sqrt\ell$. A normalized $\theta$-average absorbs the phase $-\mathrm{Im}(z)/N$. At each $z\in D$, the preceding circle estimate gives
$$
 \mathbb{E}_\theta\big||f_\theta(z)|^2-w(z)\big|
 \leq 2\cdot7\ell^{-1/4}+4\sqrt2\,\ell^{-1/2}
 \leq 27\ell^{-1/4}.
$$

The [local analytic estimate in the strict-gap proof](strict-square-root-obstruction.md) states that every holomorphic $f$ on this disk satisfies $\int_D\big||f|^2-w\big|\,d\mu\geq10^{-6}$. By Fubini, the same lower bound holds after averaging over $\theta$. Integrating the last displayed upper bound gives $10^{-6}\leq27\ell^{-1/4}$. But $\ell\geq5\cdot10^{39}>(27\cdot10^6)^4$. This contradiction proves the threshold uniformly over all binary prefixes.

The argument is a mathematical derivation. The only input from the earlier strict-gap note is its explicit local holomorphic inequality. The verified smaller [finite search witness](dyadic-search.md) and its Lean helper modules have the scopes recorded in those files.
