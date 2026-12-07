# The tenth-power Jacobsthal bound from three rank-two blocks

The existing blockwise sieve and its single exceptional prime construction give a uniform bound of order $x^{10}$ with three changes of truncation rank. This is a mathematical derivation. The algebraic Lean lemmas in this directory await kernel verification, and the full Jacobsthal implication also requires the analytic shell estimate, the elementary moment identity, the modified rank and modulus estimates, and the finite block assembly.

For $A>1$, write $C=\log 4$ and $\theta(t)=\sum_{p\le t}\log p$. Use Abel summation with $w(t)=1/(t\log t)$. The endpoint at the left has sign minus. Positivity of $\theta$ and the Mathlib inequality $\theta(t)\le Ct$ give
$$
\sum_{A<p\le A^2}1/p
\le C/\log(A^2)+C\int_A^{A^2}(\log t+1)/(t(\log t)^2)\,dt
=C(\log 2+1/\log A).
$$
The displayed antiderivative of the integral is $\log\log t-1/\log t$. For $A=2^a$ and $a\ge128$, the bound equals $2(\log 2)^2+2/a<49/50$. A smaller terminal block inherits the inequality by positivity.

Take rank two in the three outermost blocks, and retain the shifted ranks $4+2\lfloor(j-1)/2\rfloor$ for $j\ge3$. In the dyadic construction, each of the three outer blocks begins above an $A=2^a$ with $a\ge128$ once $x>2^{512}$. Let $S=\sum 1/p$, $S_2=\sum 1/p^2$ in such a block. Since all its primes exceed 100, $S_2\le S/100$. The even Bonferroni main term is exactly
$$U=1-S+(S^2-S_2)/2\ge4953/10000\ge99/200.$$
The cubic moment is at most $S^3/6$. The three rank-two losses plus the original geometric tail from rank six onward are therefore bounded by
$$3(49/50)^3/(6(99/200))+486/(256\cdot53)=414101033/419760000<99/100.$$
The lower sieve retains more than one hundredth of the full density $q$.

Put $B=2^{2^m}\le (2x)^2$ as in the degree-fifteen construction. Using the cap $x$ for each of the first two blocks gives $x^4$. In the remaining exponent, lowering the third rank from four to two subtracts $2/4$, changing $8/3$ to $13/6$. Including the seed prime and at most one exceptional prime, every modulus is at most $D=2x^5 B^{13/6}$, with $D^6\le 2^{32}x^{56}$. The two integer families are disjoint, so their joint CRT rounding cost remains at most $D$.

The square wheel gives $q^2\ge 1/(4x)$. For $H=2^{14}x^{10}$, $(Hq/100)^6\ge2^{78}x^{57}/100^6>2^{32}x^{56}\ge D^6$. Thus a window of $H$ sites contains a survivor. For $2\le x\le2^{512}$, the existing proposed fifteenth-power bound gives $Y(x)\le2^{2575}x^{10}$. The claimed uniform constant depends on this additional unverified Lean composition. The near-linear registered problem requires every positive exponent increment and remains open.

The pinned analytic input is Chebyshev.theta_le_log4_mul_x in Mathlib/NumberTheory/Chebyshev.lean at 0df444a360eaa60ab8c11dca51a86af692955474. The exact finite partial summation identity is sum_mul_eq_sub_sub_integral_mul' in Mathlib/NumberTheory/AbelSummation.lean.
