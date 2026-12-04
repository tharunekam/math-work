# Independent review of local square compatibility and the norm surface

I verified the [local construction and anisotropy argument](../fresh-positive/sparse-norm-local.md), SHA-256 `98109cc87e9e65f4a275a0c44fe62e7e5c807daa964f5397c2fb31825af8f7fb`. For **every fixed positive modulus $M$**, infinitely many distinct units-present Sidon inputs satisfy $8D(m)+1\equiv y^2\bmod M$ for some residue $y$. Separately the equation $11x^2-10y^2-160B^2=25$ has no nonconstant triple of polynomials in one parameter with rational coefficients. The two assertions address different necessary conditions on this construction.

## The modulus and the Sidon supports

Write $M=NM'$ with all prime divisors of $N$ in $\{2,5\}$ and $\gcd(M',10)=1$. Choose $L$ divisible by $\operatorname{ord}_{M'}(100)$ and large enough for $10N\mid100^L$. Arbitrarily large multiples of the order exist, including the convention that the order is one for $M'=1$. For any positive multiple $r$ of $M'$, form the stated support with zero and the terms $L(2^i+1)$, $1\le i\le r$. Scaling all exponents by $L$ preserves equalities of pair sums, so one can check uniqueness before scaling. The positive elements there are odd. Their pair sums are positive and even, disjoint from zero plus a positive element and from zero plus zero. After subtracting two, a positive pair sum is a sum of two powers of two. Distinct exponents give two binary ones, while identical exponents give a single binary one whose position recovers the repeated exponent. Thus all unordered pairs, including diagonals, have distinct sums.

Every positive power $100^s$ used in $F$ equals one modulo $M'$ and zero modulo $10N$. Therefore $F\equiv1+r\equiv1\bmod M'$, $B\equiv1\bmod M'$, $F\equiv1\bmod10N$ and $B\equiv0\bmod10N$. With $x=4F+1$, the [reviewed exact difference identity](sparse-even-digit-norm-review.md) becomes
\[
10(8D(m)+1)=11x^2-160B^2-25.
\]
On the prime-to-ten side the right-hand side is $90\bmod M'$. Cancelling ten gives $9\bmod M'$. On the other side it is $250\bmod 10N$, so integer division gives $25\bmod N$. This last step uses the *larger* modulus $10N$ before division. Since $N,M'$ are coprime, $y\equiv3\bmod M'$ and $y\equiv5\bmod N$ are compatible. In fact the same residue class $y\bmod M$ works for this entire family at this fixed $M$. Increasing $r$ through its permitted multiples strictly increases $F$ and hence $m=T_{2F}$. Moduli one and powers of two or five create no exception.

It follows that an entire finite list of modular tests can be met simultaneously by taking their least common multiple. The inputs and the chosen exponent spacing depend on that modulus. There is no assertion that a single input gives an integer square or that any fixed input passes every modulus. For fixed $L$ and large $r$, the penultimate exponent obeys $s_{r-1}=(s_r+L)/2$, so these samples have $u=4(F-B)+1>4B^{1/2}$. Their compatibility also does not conflict with the earlier finiteness theorem in the range $u\le B^{1/3-\epsilon}$.

## The polynomial obstruction

For a putative nonzero rational isotropic vector, clear denominators and divide the common integer gcd to obtain a primitive vector $(X,Y,Z)$. Reduction modulo 11 of $11X^2-10Y^2-160Z^2=0$ gives $Y^2\equiv6Z^2$. Since six is absent from the quadratic residues $0,1,3,4,5,9$ modulo 11, $Z$ must be zero modulo 11, and then so is $Y$. Back in the integer equation $11X^2$ is divisible by $11^2$, forcing $11\mid X$, contrary to primitivity.

If at least one of the three polynomials has degree $l>0$, form the vector of their $t^l$ coefficients, using zero in each lower-degree or zero polynomial. The vector is nonzero. The coefficient of $t^{2l}$ in the equation with constant right side is exactly the homogeneous form evaluated at this vector and must vanish. The rational anisotropy just proved excludes it. Constant rational solutions are possible, for example $(5,3,1)$ gives $275-90-160=25$. This proof does not exclude rational-function parametrizations, nonpolynomial integer recurrences or isolated successful integers.

I also independently checked the actual decimal differences, all pair sums, norm equation and CRT root for constructions at $M=1,3,6,7,8,18,25,28,72$. For example the discriminants were congruent to 9 both modulo 28 and modulo 72; CRT gives the respective square roots 17 and 21. These are finite checks of the constructions. The original A087597 infinitude and the existence of an unbounded sequence of successful Sidon supports remain open. I performed no Lean run or official checker submission.
