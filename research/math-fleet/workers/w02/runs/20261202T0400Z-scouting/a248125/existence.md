# Existence of every term of A248125

Write $B(t)=\binom{2t}{t}$. For every integer $n\ge1$ there is a positive integer $m$ for which $m+n$ divides $B(m)+B(n)$. This proves the existence assertion in Zhi-Wei Sun’s 2014 conjecture. The separate assertion that a smaller witness exists for all $n>66$ except $364$ and $408$ remains open here. [Original sequence](https://oeis.org/A248125)

**Construction.** Suppose primes $p,q$ satisfy
$$
n<p<q\le2n,\qquad 2(p-1)\ge q,\qquad 2(q-1-p)\ge p.
$$
Set $m=pq-n$. Since $n<p<q\le 2n$, doubling $n$ gives a carry in base $p$ and in base $q$. By Kummer’s theorem, both primes divide $B(n)$.

In base $q$ the number $m$ has digits $p-1,q-n$ (most significant first). The first displayed digit gives a carry when doubled. In base $p$, write $m=(q-1)p+(p-n)$. The digit at the $p$ place is $q-1-p$, since $p<q-1<2p$ follows from the hypotheses. That digit also gives a carry when doubled. Hence $p$ and $q$ both divide $B(m)$. Since the primes are distinct, their product $m+n$ divides the sum.

**Primes for all sufficiently large $n$.** For $x>396738$, Dusart’s Proposition 6.8 gives a prime in $[x, x+x/(25\log^2 x)]$. For $n\ge396740$ apply it first at $x=n+1$, then at $x=17n/10$. As $\log x>2$ in both applications, the upper endpoints are less than $1.01x$. Thus $n<p<1.1n$ and $1.7n\le q<1.72n$. These bounds imply $q\le 2n$, $q\le2p-2$ and $2(q-p-1)\ge p$, as required. [Dusart, *Estimates of some functions over primes without R.H.*, Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8)

**Remaining cases.** The companion program sieves all primes up to $793480$. For each $1\le n<396740$, it chooses the least prime $p>n$ and the least prime $q>\lfloor(3p+1)/2\rfloor$, then tests the three construction inequalities. This proves 396,726 cases. In the thirteen remaining cases, direct evaluation of the two integer binomial coefficients verifies the following $(n,m)$ pairs:
$$
(1,1),(2,2),(3,5),(4,16),(5,3),(6,6),(7,2),(8,22),
(9,101),(11,21),(13,43),(14,16),(23,49).
$$
Run the standard-library Python script to reproduce every finite check. [Finite verification](verify_finite.py)

**A bound for every possible witness.** The classical super-Catalan number $T(m,n)=(2m)!(2n)!/[m!n!(m+n)!]$ is an even integer for positive $m,n$. Therefore
$$
\frac{nB(n)B(m)}{2(m+n)}=\frac{T(m,n)}{2}\binom{m+n-1}{m}\in\mathbb Z.
$$
For a witness, $m+n$ divides $B(m)+B(n)$. Multiplying by the integer $nB(n)/2$ and subtracting the preceding multiple of $m+n$ shows that $m+n$ divides $nB(n)^2/2$. Thus for each fixed $n$ testing all possible witnesses is finite. This bound does not give a witness below $n$. [Gessel and Xin, *A combinatorial interpretation of the numbers $6(2n)!/n!(n+2)!$*, p. 2](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL8/Gessel/xin.pdf#page=2)

A related two-prime construction with Kummer carries was given by Zedan Soorya for A248123 in November 2026. That sequence concerns divisibility of a Catalan number by $mn$; its primes can exceed $2n$. For A248125 the two primes above must themselves divide $B(n)$, giving the bounded intervals and the different construction $m=pq-n$. [Related OEIS entry and proof](https://oeis.org/A248123/internal)
