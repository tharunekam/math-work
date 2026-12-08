# The modulo 11 classification of the cyclotomic factors

Let $k\ge0$, let $d$ be positive and odd, and set $X=53^{2^k}$. Define $C_1=(X+1)/2$ and $C_d=\Phi_{2d}(X)$ for $d>1$. Call $d$ active at $k$ if $C_d\not\equiv1\pmod{11}$. The following is an exact residue classification. The unitary-perfect hypotheses enter only in the final application.

1. If $25\mid d$, then $d$ is never active. If $5\parallel d$, remove the factor 5. The original component residue is the inverse of the reduced component residue, including the case $d=5$.
2. Write $n$ for the resulting index coprime to 5. Index 1 is active at all four classes of $k\bmod4$. If any prime $r\mid n$ satisfies $r\equiv1\pmod5$, then $n$ is never active.
3. In the remaining cases, a prime factor $r\equiv4\pmod5$ makes $n$ active at all four classes. A prime power $n=r^a$ with $r\equiv2,3\pmod5$ is also active at all four classes.
4. Otherwise $n$ has $s\ge2$ distinct prime factors, all congruent to 2 or 3 modulo 5. Put $h=n/\operatorname{rad}(n)$ and let $b$ count the **distinct** prime factors congruent to 3 modulo 5. Exactly one class of $k\bmod4$ is inactive. It is determined by

$$
3^{s-2+b}\,2^k h\equiv-1\pmod5 .
$$

Each entry gives the unique inactive $k\bmod4$ for the indicated pair. The other three levels are active.

| $s-2+b\bmod4$ | $h\equiv1$ | $h\equiv2$ | $h\equiv3$ | $h\equiv4$ |
|---|---:|---:|---:|---:|
| 0 | 2 | 1 | 3 | 0 |
| 1 | 3 | 2 | 0 | 1 |
| 2 | 0 | 3 | 1 | 2 |
| 3 | 1 | 0 | 2 | 3 |

## Proof

Work in $\mathbb F_{11}$. The residue $53=9$ has order 5, so $X=9^{2^k}$ is a nonidentity fifth root of unity. Every $1+X^e$ is a unit. The identity $X^d+1=\prod_{m\mid d}\Phi_{2m}(X)$ and Möbius inversion express $\Phi_{2d}(X)$, for $d>1$, as $\prod_{m\mid d}(1+X^m)^{\mu(d/m)}$.

If $25\mid d$, every $m$ with nonzero exponent is divisible by 5. Each term is then 2, and its total exponent is zero. For $d=5n$, $5\nmid n>1$, $\Phi_{10n}(X)=\Phi_{2n}(X^5)/\Phi_{2n}(X)$. Möbius inversion at 1 gives $\Phi_{2n}(1)=1$, as $n>1$ is odd. The identity $C_{5n}=C_n^{-1}$ holds modulo 11. For $n=1$, $C_5=(1+X^5)/(1+X)=2/(1+X)=C_1^{-1}$, and $C_1\ne1$ because $X\ne1$.

For $n>1$ coprime to 5, put $F(u)=1+9^u$ on $\mathbb F_5^\times$. Define $D_rF(u)=F(ru)/F(u)$, with $ru$ taken modulo 5. The operators commute. Möbius inversion gives

$$
C_n=(\prod_{r\mid n,\ r\ \mathrm{prime}}D_r)F(u),
\qquad u=2^k h\pmod5 .
$$

A factor $r\equiv1\pmod5$ makes the result 1. For $r\equiv4\pmod5$, $D_rF(u)=9^{-u}$. Each remaining $D_v$ multiplies the linear exponent by $v-1$, a nonzero residue modulo 5. The result is a nonidentity fifth root. For a single prime factor $r\equiv2,3\pmod5$, $F(ru)\ne F(u)$ because $ru\ne u$.

It remains to handle $s\ge2$ prime factors all congruent to 2 or 3. For every function $G$ with values in the nonzero residues modulo 11, the operator identity $D_3G(u)=1/(D_2G)(3u)$ follows from $2\cdot3=1\pmod5$. Applying all operators therefore gives $(D_2^sF)(3^bu)^{(-1)^b}$. Direct evaluation gives

| $u$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| $F(u)$ modulo 11 | 10 | 5 | 4 | 6 |
| $D_2^2F(u)$ modulo 11 | 9 | 3 | 9 | 1 |
| Exponent of 9 in the preceding row, modulo 5 | 1 | 3 | 1 | 0 |

The last row is $3u+3u^2\pmod5$. Each further $D_2$ fixes the linear coefficient and multiplies the quadratic coefficient by $2^2-1=3\pmod5$. Hence $D_2^sF(v)=9^{3v+3\cdot3^{s-2}v^2}$. Substituting $v=3^b u$ gives exactly the inactivity condition. The four possible $2^k\pmod5$ are distinct.

## Consequence for prime halves

Suppose $n_0$ is unitary perfect, 53 is its only repeated odd prime, $a=v_2(n_0)\equiv2\pmod4$, and $v_{53}(n_0)=2^kt$ with $k\ge2$ and positive odd $t$. For every active $d\mid t$, there is a prime $p\mid C_d$ for which the chain beginning at $p$ has a **composite integer half-successor** within eight steps of $v\mapsto(v+1)/2$. At $k\ge8$ this composite is odd.

Indeed, $B=2^a+1$ supplies 5, and the ordinary component $5+1$ supplies 3. If 11 divided $n_0$, the distinct ordinary component $11+1$ would supply a second factor of 3, contradicting the repeated-prime hypothesis. Thus $11\nmid n_0$. Each $C_d$ divides $R=(53^{2^kt}+1)/2\mid n_0$. An active component has a prime factor $p\not\equiv1\pmod{11}$. For every $p\mid R$, the order of $53^t$ modulo $p$ is exactly $2^{k+1}$, so $p\equiv1\pmod{2^{k+1}}$. In particular $p>5$, and $p\ne53$.

Assume for contradiction that the first eight halves are prime. Define $v_0=p$ and $v_i=(v_{i-1}+1)/2$. Along this prime prefix no vertex can be 5 or 53, since their respective predecessors would be 9 or 105. Reaching 3 or 2 would in turn require 5 or 3 as predecessor. Thus each of $v_0,\dots,v_8$ is an ordinary odd prime greater than 5. Each divides $n_0$ successively, and the additional integer $v_9=(v_8+1)/2$ also divides $n_0$, regardless of its primality. But $v_j=1+(p-1)2^{-j}\pmod{11}$, and 2 generates $\mathbb F_{11}^{\times}$. Exactly one $j\in\{0,\ldots,9\}$ gives zero, contradicting $11\nmid n_0$. Before the first failure the predecessor is an odd prime greater than 5, so its half-successor is an integer greater than one. It is composite. For $k\ge8$, $p-1$ is divisible by $2^9$, and all first eight halves are odd. Distinct components have distinct seeds because $R$ is squarefree.

In particular, take any odd $t=5^\epsilon\prod_i r_i^{a_i}$ with $\epsilon\in\{0,1\}$ and distinct primes $r_i\equiv4\pmod5$. Every one of its $\tau(t)$ components has this obstruction at every $k\ge2$. The same holds for $t=5^\epsilon r^a$ with $r\equiv2,3\pmod5$. The composite half can contain powers of 53 or, for $k<8$, factors of 2. These cases require separate accounting in any lower bound on distinct ordinary primes.

The modulo 11 cycle on the reverse map already appears in the branch's `verification/erdos1052/prime-path-classification.md`. The cyclotomic factorization, disjoint seeds and outside-prime accounting are in `verification/erdos1052/level24/fermat-indices/cyclotomic.md`. The component classification above uses the value of each cyclotomic factor to select the relevant seed.
