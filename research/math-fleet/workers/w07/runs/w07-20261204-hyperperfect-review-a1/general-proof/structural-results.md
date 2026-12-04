# Two-prime classification and an effective bound for arbitrary support

Assume throughout that $k>1$ is odd, $n>1$, and

$$k\sigma(n)=(k+1)n+k-1. \tag{1}$$

McCranie's Theorem 1 constructs solutions $p^2q$ when $p=(3k+1)/2$ and $q=3k+4$ are prime. His Conjecture 1 asks whether these exhaust all solutions. The first result below proves the converse when $n$ has at most two distinct prime factors. The second gives a uniform exponent bound for every fixed number of prime factors. The case of at least three distinct primes remains open in this work. These are elementary derivations without a claim of priority. [McCranie, *A Study of Hyperperfect Numbers*, §3](https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html)

## Preliminaries

Equation (1) is equivalent to

$$n-1=k\sum_{1<d<n,\ d\mid n}d.$$

A prime $n$ cannot satisfy this equality. For each prime $p\mid n$, the proper divisor $n/p>1$ gives $k n/p\le n-1$, hence $p>k$. In particular $n$ is odd, every $p\mid n$ is at least $k+2\ge5$, and $n\equiv1\pmod k$. A prime power is impossible because all its nontrivial proper divisors have a common prime factor dividing $n$ but coprime to $n-1$. Another consequence of (1) is $\gcd(n,\sigma(n))\mid k-1$. Since every prime of $n$ exceeds $k$, the gcd equals 1.

As $n$ is odd and $k+1$ is even, $(k+1)(n-1)\equiv0\pmod4$. Equation (1) gives $\sigma(n)\equiv2\pmod4$. In the product of the prime-power divisor sums, exactly one factor has 2-adic valuation 1 and all other factors are odd. For an odd prime $q$, $\sigma(q^f)$ is even exactly when $f$ is odd. For odd $f$, if $q\equiv3\pmod4$, the consecutive terms cancel in pairs modulo 4. If $q\equiv1\pmod4$, the divisor sum is $f+1\pmod4$. Consequently the distinguished prime $q$ and its exponent $f$ both equal 1 modulo 4. Every other exponent is even. In particular $n=q^{4a+1}m^2$, with $q\nmid m$. Also $q$ is a square modulo $k$, since $q(q^{2a}m)^2\equiv1\pmod k$.

## Theorem 1. Two distinct prime factors

If $n$ has two distinct prime factors then $n=p^2q$, $p=(3k+1)/2$, and $q=3k+4$.

**Proof.** Write $n=p^e q^f$, where $e\ge2$ is even and $f\equiv1\pmod4$. No ordering of $p,q$ is assumed. Put

$$H=\frac{p^e-1}{p-1},\quad J=\frac{q^f-1}{q-1},\quad L=p-k-1,\quad T=q-k-1,\quad M=k(k+1)-LT.$$

Both $L,T$ are positive. Substitute $p^e=1+(p-1)H$, $\sigma(p^e)=1+pH$ and the corresponding formulas for $q$ into (1). The result is

$$M HJ=L H+T J+k. \tag{2}$$

In particular $M\ge1$, $LT\le k(k+1)-1$, and $L+T\le LT+1\le k(k+1)$. Also $p,q<(k+1)^2$, since each of $L,T$ is less than $k(k+1)$.

If $e,f\ge3$, then $H,J>(k+1)^2=:U$, so (2) gives

$$0<M<\frac{L+T}{U}+\frac{k}{U^2}\le\frac{k}{k+1}+\frac{k}{(k+1)^4}<1.$$

If $f\ge5$, it follows that $e=2$. Now $H=p+1$ and (2) yields

$$[M(p+1)-T] J=L(p+1)+k=p^2-kp-1.$$

The right side is a positive integer less than $p^2$. But $J\ge q^4>(k+1)^4>p^2$, which is impossible. Thus $f=1$.

Substituting $f=1$ into (1) gives

$$q(LH+1)=kpH+1.$$

Hence $q=1+jH$ for a positive integer $j$, and $j(LH+1)=kp-L<p^2$. If $e\ge4$, then $H\ge1+p+p^2+p^3>p^2$, a contradiction. So $e=2$ and $H=p+1$, which also gives $1\le j<p$. The equivalent identity $n-1=k(\sigma(n)-n-1)$ now reads

$$k=\frac{jp^2+p-1}{(j+1)(p+1)}.$$

The numerator is $j-2\pmod{p+1}$, hence $j\equiv2\pmod{p+1}$. The bound on $j$ forces $j=2$. Thus $q=2p+3$ and $k=(2p-1)/3$, as asserted.

A second check of the $f=1$ reduction writes $D=LH+1$. From $Dq=kpH+1$, one obtains $D(q+p)=p^{e+1}+1$ and $(p-1)D=Lp^e+k$. Eliminating $p^e$ gives $D\mid pk-L$, the same obstruction obtained above from $jD=pk-L$.

## Theorem 2. A uniform exponent bound for fixed support size

Let $r=\omega(n)$, $n=\prod_{i=1}^r p_i^{a_i}$, and $B=k(3r+1)$. Then

$$n\le B^{4^r-1},\qquad
\max_i a_i\le 2^{2r-1}\frac{\log B}{\log(k+2)}
\le 2^{2r-1}\left(1+\frac{\log(3r+1)}{\log5}\right). \tag{3}$$

In particular, for any fixed $k,r$ there are finitely many candidates with a computable cutoff. The exponent bound on the far right is uniform in $k$.

**Proof.** Write $A=\sigma(n)/n=(k+1)/k+(k-1)/(kn)$. Every local divisor ratio is

$$a(p,e)=\frac{\sigma(p^e)}{p^e}=b(p)(1-p^{-e-1}),\qquad b(p)=\frac{p}{p-1}.$$

The product of the $b(p_i)$ is less than 2. Indeed $n\ge25$ and $k\ge3$ give $A<4/3+1/25<3/2$, and

$$\prod_i\frac{b(p_i)}{a(p_i,a_i)}\le \prod_{m=5}^\infty(1-m^{-2})^{-1}=\frac54.$$

The last product telescopes. Thus even the product of all the local upper bounds is less than 2.

Sort the $2r$ entries $p_i,p_i^{a_i}$ in nondecreasing order as $x_1,\ldots,x_{2r}$. At a tie for the same prime take its prime entry first. After processing the entries preceding $x_j$, define a rational number $F$ by multiplying one factor per prime. Before its prime entry the factor is 1. Between its two entries use $b(p_i)$. Once its prime power has been processed use $a(p_i,a_i)$. Let $D$ be the product of $p_i-1$ for factors of the second kind and $p_i^{a_i}$ for those of the third. The denominator of $F$ divides $D$, and $D\le\prod_{h<j}x_h$. For each settled prime use only its power entry on the right, and for each intermediate prime use only its prime entry.

For every stage $F\ne(k+1)/k$. If some factor is intermediate, its 2-adic valuation is at most $-1$. Across all settled factors the total 2-adic valuation is at most 1, since $\nu_2(\sigma(n))=1$. Thus $\nu_2(F)\le0$, whereas $\nu_2((k+1)/k)\ge1$. If no factor is intermediate, the denominator of $F$ divides $n$, which is coprime to $k>1$. This prevents equality with the reduced fraction $(k+1)/k$. It follows that

$$\left|F-\frac{k+1}{k}\right|\ge\frac1{kD}. \tag{4}$$

For an unseen prime the local error is at most $1/(p_i-1)\le5/(4x_j)$, since $p_i\ge x_j$ and $p_i\ge5$. An intermediate factor has local error $1/[p_i^{a_i}(p_i-1)]\le1/(4x_j)$; settled factors have error zero. In the telescoping difference of the products $F$ and $A$, the remaining multiplier in each summand is at most the product of all the $b(p_i)$, hence below 2. Therefore $|F-A|\le(5r/2)/x_j$. Also $|A-(k+1)/k|<1/n\le1/x_j$. Combining with (4) gives

$$x_j\le k(3r+1)D\le B\prod_{h<j}x_h.$$

Induction yields $x_j\le B^{2^{j-1}}$. Multiplying over all $2r$ events gives $(\prod p_i)n\le B^{4^r-1}$, implying the stated bound for $n$. Every $p_i^{a_i}\le x_{2r}\le B^{2^{2r-1}}$ and every $p_i\ge k+2$. Taking logarithms proves (3).

## Remaining obstruction

The two-prime positive-remainder identity (2) uses the absence of all other local factors. For three or more primes, omitting a cofactor changes both the residual coefficient and the parity of the divisor sum. The uniform bound (3) controls exponents after the number of distinct primes is fixed. As $r$ increases it gives no contradiction, and even for $r=3$ it allows unbounded $k$. Excluding these possibilities, or exhibiting one actual solution of (1) among them, is still required for Conjecture 1.
