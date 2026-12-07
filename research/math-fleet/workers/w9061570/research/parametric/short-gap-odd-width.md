# Odd widths in short-gap rational parametrizations

Let $P,C$ be any nonempty fixed preceding product and its decimal code. Let the last two primes have exponent one, with the first having $j$ digits and the second $j+k$ digits. This result imposes no upper bound on the prefix. Fix $k\ge0$ with $H=10^k\le C$ and a positive integer $d$. Then no two rational functions with rational coefficients, evaluated at $10^{j/d}$, give a fixed point with these factors for infinitely many odd $j$.

The original concatenation gives $P>100C$ and the shifted product identity from the two-singleton note. Its quadratic factor is
$$K(V)=100PCHV^2+(10P+1000)HV+P.$$
Its discriminant, divided by 100, is $H[H(P+100)^2-4P^2C]$. Since $P>100C\ge100$ and $H\le C$, this is strictly negative. Thus $K$ has no real root.

Suppose infinitely many odd widths give the alleged factorization. Restrict to an infinite residue class $u$ modulo $d$, and set $Y=10^{(j-u)/d}$. As in the two-singleton argument, rational functions become polynomials because the specialized values are integers, and the rational descent of each rescaled polynomial makes all coefficients rational. For a nonzero term $c_i X^i$ of either original polynomial, its rescaled coefficient $c_i 10^{ui/d}$ is rational. Taking its 2-adic valuation gives $d\mid ui$. Put $g=\gcd(u,d)$ (including $g=d$ for $u=0$). Thus every nonzero index is divisible by $d/g$.

Consequently both shifted factors $P r(X)-10$ and $Pq(X)-100H X^d$ are polynomials in $Z=X^{d/g}$. The first has degree $g$ in $Z$ because $r$ has exactly $j$ digits. The product equals $K(Z^g)$, of degree $2g$, so the second has degree $g$ as well. Because $g$ divides each of the odd widths $j$ on this subsequence, $g$ is odd. The first shifted polynomial would have a real zero, contrary to $K(Z^g)>0$ for every real $Z$.

This also excludes all infinite rational parametrizations of this form for short gaps when $d$ itself is odd, irrespective of the parity of the widths. The quadratic may remain reducible after some even power substitutions outside the finite-prefix results, so the restriction on parity is material.
