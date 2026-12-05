# A finite obstruction for Sidon sets in sparse residue classes

Let $0\le a_0<a_1<\cdots$ be a Sidon sequence of integers. Let $m\ge1$, let $R\subseteq\mathbb Z/m\mathbb Z$ have $s$ elements, and suppose that $a_i\bmod m\in R$ for $L\le i<4^p$. If
$$
  96ds<m,\qquad 2L\le p,\qquad 24s<p ,
$$
then some $k\in[p,2p]$ satisfies $a_{2^k}>d\,k\,4^k$. Only the marks through index $4^p$ enter the argument.

Lean verified the finite window with these constants, the general residue criterion, and the zero critical liminf for Sidon sets whose sufficiently large members are prime. The real-valued energy lemma also gives the sharp coefficient below. [Finite window and residue criterion](W69SiftedDensity.lean) · [Prime corollary](W69PrimeDensity.lean) · [Declaration audits](receipts/prime-sidon-and-regular-digit-kernel.json)

## Energy at geometric cutoffs

Suppose $b_j\ge0$ and $\sum_{j<4^h} b_j\ge B\,2^h$ for $0\le h\le p$, with $B\ge0$. Then
$$
  3\sum_{j<4^p} b_j^2\ \ge\ (p+3)B^2 .
$$
To see this, put $v_0=B$ and $v_j=B/(3\cdot2^h)$ for $4^h\le j<4^{h+1}$. The prefix sums of $v$ are exactly $B\,2^h$ at the constrained cutoffs. The weight $v$ decreases only at those cutoffs. Finite summation by parts with final weight zero gives $\sum_j v_j(b_j-v_j)\ge0$. Expanding $\sum_j(b_j-v_j)^2$ yields $\sum_j b_j^2\ge\sum_j v_j^2=B^2+pB^2/3$. Equality holds for $b=v$.

## Application to the marks

Suppose $a_{2^k}\le d k4^k$ for every $p\le k\le 2p$. Put $u=2^p$, $t=2dpu^2+1$, and $F=\{a_i:L\le i<u^2\}$. Let $b_j$ count marks of $F$ in $[jt,(j+1)t)$. For $0\le h\le p$, the cap at $p+h$ gives
$$
  a_{u2^h}\le d(p+h)(u2^h)^2<4^h t .
$$
All retained indices $L\le i<u2^h$ occur below $4^h t$. Since $2L\le p\le u$, their number is at least $u2^h/2$. Applying the energy bound to $2b_j$ with $B=u$ gives
$$
 (p+1)u^2\le12\sum_{j<4^p}b_j^2 .
$$
The finite residue inequality bounds the sum on the right, before multiplication by 12, by $s\bigl(|F|+2\lfloor(t-1)/m\rfloor\bigr)$. Now $|F|\le u^2$, so multiplication by $m$ and division by $u^2$ give
$$
 (p+1)m\le12sm+48dsp .
$$
Both terms on the right are strictly less than $pm/2$ by the two strict assumptions on $s$. This contradicts the inequality. [Finite residue inequality](W69ResidueEnergy.lean)

## Consequence for the critical liminf

Suppose that for each positive $C$, some modulus $m$ and some set of residues $R$ with $C|R|<m$ contain all sufficiently late marks modulo $m$. Given $d,N$, take $C=96d$ and any $p\ge\max(N,2L,24|R|+1)$. The finite obstruction yields the dyadic rank escape for this $d,N$. The rank criterion then gives the zero liminf in Erdős 1191(i). [Dyadic rank criterion](W69Density.lean)

This applies when all sufficiently large members of a Sidon set are prime. For any positive integer $D$, there is an $m\ge1$ with $D\varphi(m)<m$. Indeed, choose $N$ with harmonic sum $H_N>D$ and put $q=N!$. If every divisor $e$ of $q$ satisfied $e\le D\varphi(e)$, then
$$
 qH_N=\sum_{d\le N}q/d\le\sum_{d\mid q}q/d
 =\sum_{e\mid q}e\le D\sum_{e\mid q}\varphi(e)=Dq,
$$
where the first sum starts at one. Choose such an $m$ and discard the finitely many exceptions and the primes at most $m$. The remaining primes occupy only the $\varphi(m)$ unit classes. This proof of the zero critical liminf uses the divergence of the harmonic series. The stronger quantitative bound uses the prime product estimate. [Quantitative bound](RESIDUE-SUPPORT.md)
