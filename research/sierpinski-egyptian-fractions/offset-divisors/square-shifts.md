# Reusing a prime factor in the weighted divisor branch

For a fixed allowed offset write $5x=p+m$, $x=Bn$, $5B=m+1$, and $p\equiv n\bmod m$. If $A,C\mid B$, $d,e\mid n$, and $m\mid A+Cde$, take $a=A(n/d)$ and $b=Ce$. These both divide $x$, and
\[
 a+pb\equiv(n/d)(A+Cde)\equiv0\pmod m.
\]
This is the literal weighted alternative. It works even when $n$ is not coprime to $m$ and $d,e$ share factors. In particular a single prime factor $\ell\mid n$ suffices if either $\ell$ or $\ell^2$ is a negative ratio of scale divisors modulo $m$. More generally, if $\ell^h\mid n$, every power through $\ell^{2h}$ can be tested this way by distributing its exponent between $d$ and $e$.

The 72-shift count of immediate unit classes increases from 5,184 to **9,786**, with 4,602 genuinely additional classes across 60 offsets. In the single-factor sieve the sum of the per-modulus class proportions rises from $5.8993370262\ldots$ to $9.8595242837\ldots$. The earlier elementary multishift sieve proof therefore gives $O_\epsilon(X/(\log X)^{9.8595242837\ldots-\epsilon})$ for indices unreached by these immediate prime tests. Requiring the denominator to be prime increases the exponent by 1. This argument uses one prime divisor of a shifted form at a time. The separate unrestricted growth argument gives the stronger asymptotic exponent $58.6055\ldots$ but needs bounded-multiplicity exceptions, which the single-factor tests avoid.

The source also gives the count of unit classes reached when the shifted integer is known to contain $\ell^h$. At $h=2,3,4,8,16,32$ the respective numbers are 19,092, 28,350, 37,158, 70,400, 126,892 and 216,688. The class proportions for $h>1$ are pointwise statistics conditional on a repeated prime factor. Run `node square-shifts.mjs` and compare to `square-shifts.json`; the program rechecks each positive modular numerator and cross-checks its totals against the independent cyclic-subgroup classification.
