# Remainders for the exponent-nine McCranie equation

McCranie’s conjecture remains open. These three manuscripts concern an odd integer $k\ge3$ and three distinct primes satisfying $k\sigma(n)=(k+1)n+k-1$, where $\sigma$ sums the positive divisors. The Euler prime $q$ has exponent nine.

| Prime order | Result |
| --- | --- |
| $q<p<r$, $n=q^9p^4r^2$, $r>q^2$ | Three Euclidean divisions determine the only possible $p,\ell,d,r$ from $k,q$, where $\ell=(q-k-1)p-(k+1)(q-1)$. Any solution must have $\ell>2\gcd(k,q-1)^2$. [Manuscript](mccranie-residual-review-20261203/smallest-large-euclidean-chain.md) · [Independent review](mccranie-euclidean-independent/euclidean-chain.md) |
| $q<p<r$, $n=q^9p^4r^2$, both size branches | Each fixed positive $\ell$ gives an explicit finite domain for the four integers. The bounds depend on $\ell$. The case where $\ell$ grows remains open. [Manuscript](mccranie-residual-review-20261203/smallest-fixed-ell-finiteness.md) · [Independent review](mccranie-euclidean-independent/fixed-ell.md) |
| $p<q<r$, $n=p^4q^9r^2$ | On candidates satisfying the stated quotient and defect filters, the Euler equation is equivalent to one congruence modulo $q^9$. At most one positive root lies in the specified interval. The norm and continued-fraction deductions assume the candidate satisfies the equation. [Manuscript](mccranie-residual-review-20261203/middle-single-modulus.md) · [Independent review](mccranie-single-modulus-independent/review.md) |

The manuscripts and reviews give the mathematical arguments. The accompanying Python scripts check selected polynomial identities and numerical inequalities using SymPy and exact rational arithmetic. The manifest records each reviewed source digest, staged digest, and link edit. [Manifest](MANIFEST.json)
