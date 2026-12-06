# The two-constant condition at bounded squarefree kernels

For positive integers \(u,v\), let \(e,f\) be the squarefree parts of \(1+u^2,1+v^2\). If \(e\ne f\) and \(\max(e,f)\le2000\), then
\[
(1+u^2)(1+v^2)(1+uv)
\]
is never a square. There is no upper bound on either integer. This excludes a class of possible seeds for [the weighted two-constant construction](WeightedConstants.md).

## Coverage of all heights

For squarefree \(d>1\), positive solutions \(x^2-dy^2=-1\) exist precisely when the continued fraction of \(\sqrt d\) has odd period. In this case all positive solutions are the positive odd powers of its least positive unit of norm \(-1\) in \(\mathbb Z[\sqrt d]\). These are the integral coefficients in this particular order. These classical facts follow from the continued-fraction solution of Pell's equation and the cyclic positive-unit group. [Continued fractions and Pell's equation](https://mathworld.wolfram.com/PellEquation.html)

The period calculation finds 278 eligible fields for \(2\le d\le2000\). For example, the least negative unit for \(d=1621\) has rational part \(56116404965454319198851772383057215250\). The independent checker finds the first convergent of norm \(1\) or \(-1\), using arbitrary-precision integers. A first norm \(1\) excludes that field. The value \(d=1\) cannot occur since \(x^2+1\) is strictly between successive squares for \(x>0\).

For two eligible fields put \(D=ef/\gcd(e,f)^2\). The remaining necessary and sufficient condition is \(1+uv=Dz^2\). The [mixed-tower proof](MixedPellTowers.md) justifies the opposite-parity obstruction, the local obstructions at primes dividing only one kernel, and the forced odd divisors of each exponent. It also proves that checking all compatible pairs of index residues modulo a common period is sufficient to reject every pair of exponents.

| Disjoint cases | Number of field pairs |
|---|---:|
| Opposite trace parities | 16,185 |
| A single prime from one kernel precludes the other trace | 11,977 |
| Complete simultaneous index sieve | 10,341 |
| Total | 38,503 |

The simultaneous sieves use 12,958 individual test-modulus entries. The largest common index modulus needed is 12,252,240. The pairs \((73,1153),(145,409),(193,1129)\) reach that modulus. For example, the \((145,409)\) calculation first proves the two exponents divisible by 41 and 5 respectively, then rejects all compatible residues of the remaining odd factors.

## Reproduction

Run the following from this directory.

~~~sh
node verify-bounded-kernels.mjs
~~~

The [certificate](bounded-kernel-certificate.json) omits parity rows because the checker recomputes these directly. A three-entry row gives the two kernels and an obstructing prime. Each other row gives the kernels, both required index divisors, the last common index modulus, and the list of modular tests. The checker reconstructs every quadratic-ring trace orbit and checks that every surviving pair of residues is eliminated. The discovery program instead generated trace sequences by a scalar recurrence and computed multiplicative orders to restrict exponents.

The preceding [initial-trace result](MixedPellTowers.md) applies to a different range. The equal-kernel condition continues to have its own separate arithmetic.
