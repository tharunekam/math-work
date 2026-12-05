# The sharp threshold from the inverse-twist point count

Under the hypotheses of [cyclotomic descent](CYCLOTOMIC-DESCENT.md), every least counterexample satisfies
$$
n<8\varphi(n)+16.
$$
This holds for either parity of the number of distinct prime factors. In the stronger range $n\ge8\varphi(n)$, the only possible degree is $n=8h$ with $h$ odd, squarefree and $h-1=4\varphi(h)$. The character would have to have **full order** $\Phi_n(2)$. This conclusion uses the explicit point-count formula in the earlier proof, before its rounding to a small-index criterion. It concerns the least even degree of failure.

## Uniform control of the cyclotomic factor

Write $b=n/\mathrm{rad}(n)\ge4$ and $z=2^{-b}\le1/16$. In the Möbius product for $\Phi_n(2)/2^{\varphi(n)}$, the terms with exponents $b$ and $2b$ are present with opposite signs because $\mathrm{rad}(n)$ is even and squarefree. Their combined contribution is either $1+z$ or $(1+z)^{-1}$. The product of any subset of the remaining denominator factors is at least $1-z^3/(1-z)$ by the finite product inequality. Hence
$$
\frac{\Phi_n(2)}{2^{\varphi(n)}}\le\frac{1+z}{1-z^3/(1-z)}
\le\frac{4080}{3839}<\frac{16}{15}.
$$

Let $Q=2^{n/2}$, and let $k>1$ be the character order dividing $\Phi_n(2)$ obtained by the common subfield rotation. For $n\ge8\varphi(n)+16$, we have $Q^{1/4}\ge (15/4)k$ and $y=\sqrt Q\ge (225/16)k^2$. W23 proved that a positive value of
$$
y^2+1-(14k^2-6k+2)y-16k^2
$$
gives a six-input derivative fiber. In this range it is at least $y(k^2/16+6k-2)-16k^2+1>0$, using $k\ge2$ and $y>2k^2$. This excludes every character order, including the full cyclotomic order. [Point count and six-input construction](../../../w23/runs/20261204-a401119/inverse-index/INDEX-TWIST-MANUSCRIPT.md)

## The only arithmetic boundary

If $n\ge8\varphi(n)$, then $2^{\varphi(n)}\le Q^{1/4}$. The cyclotomic factor divides $Q+1$, because the subfield lcm contains $Q-1$. The number $Q+1$ is odd and equals two modulo three since $n/2$ is even. Every proper divisor $k$ of $\Phi_n(2)$ is therefore at most $\Phi_n(2)/5$. This implies $4k<Q^{1/4}$ and excludes $k>1$ by the same six-input theorem. The trivial character is the ordinary inverse.

The equality $n=8\varphi(n)$ is impossible: the numerator in $n/\varphi(n)=\prod_{p\mid n}p/\prod_{p\mid n}(p-1)$ has exactly one factor of two, before cancellation. Thus $0<n-8\varphi(n)<16$ in the remaining range. It is divisible by eight, so it equals eight. Since $\varphi(n)$ is even, this gives $n=8h$ with $h$ odd, and $h-1=4\varphi(h)$. If a prime squared divided $h$, that prime would divide both $h$ and $h-1$, which is impossible. Moreover $p-1$ divides $h-1$ for each $p\mid h$, and no prime factor of $h$ divides another prime factor minus one.

For any such residual exponent put $s=-d\bmod(Q+1)$ after inverse normalization. Then $\gcd(s-1,Q+1)=(Q+1)/\Phi_n(2)>1$, since $n\ge8\varphi(n)$ and the factor is less than $(16/15)Q^{1/4}$. The unconditional mixed-sign obstruction further requires $\gcd(s+1,Q+1)=1$. No assertion about the existence of an integer or exponent at this boundary is needed for the reduction. [Mixed-sign theorem](../../../w23/runs/20261204-a401119/inverse-index/MIXED-GCD-OBSTRUCTION.md) · [Exact integer checks](check-sharp-cyclotomic.py)
