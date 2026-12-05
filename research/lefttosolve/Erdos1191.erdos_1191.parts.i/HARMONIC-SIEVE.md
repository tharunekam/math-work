# A finite harmonic bound for sifted Sidon sets

Let $A$ be a Sidon set of positive integers, and let $A(u)$ count its elements through $u$. Fix positive integers $m,t,K$ and a nonnegative integer $y$. Suppose the elements of $A$ in $(y,Kt]$ occupy at most $s$ residue classes modulo $m$. Put $B(j)=\max\{0,A(jt)-A(y)\}$, $N=B(K)$ and $H_K=\sum_{i=1}^K1/i$. Then
$$
 H_K\min_{1\le j\le K}\frac{B(j)^2}{jt}
 \le \frac{4s}{t}\left(N+2\left\lfloor\frac{t-1}{m}\right\rfloor\right).
$$

Divide the retained marks into intervals $((i-1)t,it]$ with populations $b_i$. Their first $j$ bins contain exactly $B(j)$ marks, including when $jt\le y$. Set $c=\min_{1\le j\le K}B(j)/\sqrt j$ and $v_i=1/(2\sqrt i)$. Rationalizing the difference of square roots gives $v_i\le\sqrt i-\sqrt{i-1}$. Every prefix of $b$ therefore has sum at least $c$ times the corresponding prefix of $v$. Summation by parts with decreasing $v_i$ yields $\sum_i v_i(b_i-cv_i)\ge0$. Expanding $\sum_i(b_i-cv_i)^2$ now gives $\sum_i b_i^2\ge c^2\sum_i v_i^2=c^2H_K/4$. [Prefix energy comparison](W69Energy.lean)

Split each bin by residue class. Cauchy–Schwarz costs a factor of at most $s$. Across all bins, an unordered pair in the same class gives a positive multiple of $m$ strictly smaller than $t$. Distinct pairs give distinct differences. Hence $\sum_i b_i^2\le s(N+2\lfloor(t-1)/m\rfloor)$. Combining the inequalities gives the result. To use the Lean convention for bins, replace each retained mark $a$ by $a-1$. This preserves differences and the number of occupied residue classes. [Finite residue bound](W69ResidueEnergy.lean)

The coefficient $1/4$ in the prefix energy step is asymptotically sharp. Take $b_i=\sqrt i-\sqrt{i-1}$, so that $c=1$. For $i\ge2$, $b_i^2\le1/(4(i-1))$. Thus the square energy lies between $H_K/4$ and $1+H_{K-1}/4$.

## Sidon subsets of the primes

For an integer $y\ge3$, let $m$ be the product of the primes up to $y$. Set $h=\lceil\log y\rceil$, $K=y^{yh}$, $t=m^2Ky^2$ and $X=Kt$. All primes greater than $y$ are units modulo $m$, so take $s=\varphi(m)$. The reciprocal of $s/m$ is the product of the geometric series for the primes through $y$. Its expansion contains $1/r$ for every $1\le r\le y$, giving $s/m\le1/H_y$. Distinct positive differences give $N\le1+\sqrt{2X}$. Thus $mN/t\to0$.

We have $\log m\le y\log y$ and $\log K=yh\log y$. Since $\log X=2\log K+2\log m+2\log y$, it follows that $\log X/\log K\to2$ and $\log\log X/\log y\to1$. At a minimizing cutoff $n=jt$,
$$
 B(j)^2\frac{\log n\,\log\log n}{n}
 \le 4\frac{s}{m}\left(2+\frac{mN}{t}\right)\frac{\log X\,\log\log X}{H_K}.
$$
The harmonic-number bound $H_r\ge\log(r+1)$ gives an upper limit of 16 on the right. The deleted contribution is at most $y\sqrt{\log X\log\log X/t}$, which tends to zero. Since $n\ge t\to\infty$, this proves
$$
 \liminf_{n\to\infty} A(n)\sqrt{\frac{\log n\,\log\log n}{n}}\le4 .
$$
The same argument applies with finitely many nonprime exceptions by taking $y$ larger than all of them. The finite cutoff bound supplies a discrete proof. A finer choice of weights and Mertens' theorem give the sharper constant in the separate quantitative argument. [Sharper prime bound](RESIDUE-SUPPORT.md)

The two new Lean files for the finite harmonic estimate are undergoing a pinned kernel check. The limit calculation in this note is a written proof.
