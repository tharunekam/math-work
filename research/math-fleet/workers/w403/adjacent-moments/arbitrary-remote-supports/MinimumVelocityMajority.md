# A majority of moving marks at the least velocity

In a nonconstant positive collision ray for the ordinary and exceptional factorial moments, let $k,j$ count the moving marks on the ordinary and exceptional sides. Their common smallest velocity is $u$. Let $a,b$ be its multiplicities on the two sides. Fixed supports and the remaining velocities and offsets are unrestricted. Then

| Moving counts | Necessary condition at the minimum |
|---|---|
| $j+2>k$ | $k+1$ and $k-a+1$ are powers of two, and $a\ge(k+1)/2$. |
| $j\ge k+1$ | $a$ is divisible by 3 and $a\ge3(k+1)/4$. |
| $k>j+2$ | $j+3$ and $j-b+3$ are powers of two, and $b\ge(j+3)/2$. |

The [endpoint and empty-base argument](RankOneCap.md) already excludes $k=j+2$. The [moving-count bounds](FiveImpossible.md) give $k\ge15$, $j\ge13$. Consequently on at least one side **at least eight moving marks have the same smallest velocity**. When $j\ge k+1$ at least twelve ordinary marks have that velocity. These constraints apply with any number of distinct velocities. They concern potential infinite families in the registered problem of @kamijyojapan, whose two residuals also allow isolated finite configurations. The earlier prime comparison is in [PrimeTopDegree.md](PrimeTopDegree.md), and the earlier ternary pair identities are in [SevenMoving.md](SevenMoving.md) and [VelocityMultiplicity.md](VelocityMultiplicity.md).

## Divisibility at every velocity boundary, including ties

Write $A_r$ for the sum of the $r$ largest ordinary moving velocities and $B_q$ for the analogous exceptional sum. Extend each sum by zero below zero and by the full sum above its available cardinality. The full sums agree because they are the degrees of polynomials with positive coefficients. Let $C,F$ be the fixed ordinary and exceptional bases of positive dyadic marks. The polynomial contribution from $t$ chosen moving marks on side $d=1,3$ is $(d)_t W_{d+t}(\text{base})$ times the product of their weights.

For every $1\le r\le k$ with $A_r>B_{r-2}$, let $v$ be the velocity in position $r$, let $h$ be the number of ordinary velocities strictly greater than $v$, and let $U$ be the dyadic weights in the tied class at $v$. Then
\[
 \operatorname{oddpart}(r+1)\ \mid\ e_{r-h}(U).
\]
Integer divisibility is read in $\mathbb Z[1/2]$ if offsets have been translated to negative integers. At a completed class $e_{r-h}(U)$ is the product of its dyadic weights, so $r+1$ must be a power of two.

Indeed, take any odd $p^s\Vert r+1$. Reduce the coefficient at degree $A_r$ modulo $p^{s+\nu_p(r!)}$. Every larger ordinary subset vanishes by its factorial multiplier. Smaller ordinary subsets have strictly smaller degree. All exceptional subsets with at least $r-1$ marks vanish, while their smaller subsets cannot reach $A_r$. The ordinary subsets of size $r$ attaining $A_r$ must contain all $h$ strictly larger marks and exactly $r-h$ marks from $U$. Their fixed factor $W_{r+1}(C)$ is $1\bmod p^s$. The greater marks contribute multiplicative units at $p$. Dividing by the $p$-part of $r!$ gives the assertion.

Interchanging the sides proves the following dual statement. For $1\le q\le j$ with $B_q>A_{q+2}$, the elementary symmetric sum of the partially selected exceptional class is divisible by $\operatorname{oddpart}(q+3)$. The modulus at $p^s\Vert q+3$ is $p^{s+\nu_p((q+2)!)}$. The denominator 2 on the exceptional side is a unit. These statements include the earlier comparison for a prime terminal order and a unique top subset. For example, $A_2>B_0=0$ forces the second- and third-largest ordinary moving velocities to agree: a completed size-two prefix would give the impossible power of two $3$.

## Applying the boundary criterion across the entire minimum class

When $j+2>k$, consider $k-a\le r\le k$, $r\ge2$. The ordinary side omits precisely $k-r$ marks at velocity $u$. The exceptional top $r-2$ omits $j-r+2>k-r$ marks, each of velocity at least $u$. Equal total velocity therefore gives $A_r>B_{r-2}$. In particular $k+1$ is a power of two. At the lower endpoint $r=k-a$, all larger marks have been selected and none from the minimum class, proving that $k-a+1$ is a power of two as well. If that endpoint is 0 or 1, the same conclusion holds directly. Since $a>0$, subtracting two distinct powers of two gives $a\ge(k+1)/2$.

In fact writing $M$ for the minimum-class weights and $K_0=k-a+1$, the proof covers every $0\le t\le a$:
\[
  \operatorname{oddpart}(K_0+t)\mid e_t(M).
\]
The right side is 1 at $t=0$. The same result on the exceptional side for $k>j+2$ uses $K_0=j-b+3$. Here $j-b>0$: if every exceptional speed were $u$, the ordinary side's larger number of marks would have a larger total degree. Comparing the omitted minimum marks gives $B_q>A_{q+2}$ for all $j-b\le q\le j$. This proves the dual majority.

A further formulation is that the primitive, with constant term zero, of $Z^{K_0-1}\prod_{w\in M}(1+wZ)$ has all its coefficients in $\mathbb Z[1/2]$. Translating the variable by any dyadic rational preserves this property. In particular, for every odd prime $p$, the multiplicity of any nonzero residue among the reduced weights cannot be $p-1\bmod p$. Indeed the derivative of a polynomial over $\mathbb F_p$ can have no root of such multiplicity: translate the root to zero and examine the first nonzero coefficient of the derivative. Here the derivative remains nonzero because the leading coefficient is a product of units.

## Three quarters when there are more exceptional movers

Assume $j\ge k+1$. The leading coefficients show $3\mid W_{k+1}(C)$ since the interval $k+1,\ldots,j+2$ contains a multiple of 3. The fixed equation gives $W_1(C)=W_3(F)\equiv1\bmod3$. The moment $W_d(C)$ depends only on $d\bmod3$ modulo 3, and is 1 if $3\mid d$. Thus $k\equiv1\bmod3$ and $W_2(C)\equiv0$. At total degree minus $u$, exactly one minimum mark is omitted. The ordinary coefficient contains $(k-1)!W_k(C)$, the product of all ordinary moving weights, and the sum of the reciprocals of the ordinary minimum weights. Every exceptional contribution contains $(j+1)!/2$. Since $k,\ldots,j+1$ contains a multiple of 3, and $W_k(C)=1\bmod3$, the reciprocal sum is zero modulo 3. Each dyadic residue agrees with its own reciprocal modulo 3.

For completeness put $P(X)=\sum w X^v$ on the ordinary moving marks, and $N(Y)=\sum_v n_v Y^v$ for their multiplicities. Working in $\mathbb F_3$, write $c=W_2(C)$. The exceptional positive-degree polynomial vanishes. On the ordinary side only singleton and pair terms remain. The identity is therefore
\[
             N(X^2)=P(X)^2+cP(X).
\]
It follows that $(P(X)-c)^2=N(X^2)+c^2$. A polynomial whose square is even has a single parity, by comparing its values at $X$ and $-X$ in the integral domain $\mathbb F_3[X]$. Thus $N(Y)+c^2=Y^\epsilon U(Y)^2$ for $\epsilon=0$ or 1. If $c\ne0$, only the even parity is possible, so the sum of ordinary dyadic marks at each odd velocity is zero modulo 3.

In the branch under consideration $c=0$. At degree $2u$ the coefficient of $P^2$ is the square of the minimum-class weight sum, which has just been shown to vanish. Therefore $3\mid a$. The endpoint powers $k+1$ and $k-a+1$ are congruent modulo 3, so their distinct exponents have the same parity. Their ratio is at least four, giving $a\ge3(k+1)/4$.

[The independent coefficient replay](verify-minimum-majority.cjs) constructs both complete moment polynomials by subset cardinality, using exact integers. It checks 3,193 prime-power rows, including 1,406 with a partially selected tied class and 370 with a higher prime power, as well as 15,606 ternary coefficient identities. [The saved counts](minimum-majority-check.json) give the precise scope of the calculation. The inequalities above are proved for all orders.
