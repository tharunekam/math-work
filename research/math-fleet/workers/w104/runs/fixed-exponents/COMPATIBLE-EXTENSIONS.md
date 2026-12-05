# Derivative-one obstructions at degrees where the exponent is a unit

For odd $d>1$ with $3\nmid d$, let $F_d=(X+1)^d+X^d+1$ over the binary field. Remove all copies of $X$, $X+1$, and $X^2+X+1$ and call the remaining polynomial $R_d$. The earlier W23 note `notes/GEOMETRIC-ROOTS-OVER-ONE.md` classified the exponents with constant residual. It left open the compatibility of a geometric root with the permutation requirement. This calculation determines that compatibility for every fixed exponent in a finite number of operations.

## Criterion

Let $S_d$ be the set of degrees of the distinct irreducible factors of $R_d$. For $r\in S_d$ write $m_r=\operatorname{lcm}(2,r)$. An even positive degree $n$ with $\gcd(d,2^n-1)=1$ has more than four points in the normalized derivative-one fiber if and only if $r\mid n$ for some $r\in S_d$. Indeed, a degree-$r$ polynomial irreducible over the binary field has a root in the extension of degree $n$ precisely when $r\mid n$. All four points of the subfield of order four belong to the fiber and are disjoint from the roots of $R_d$.

Consequently an obstruction at a permutation degree exists if and only if some $r\in S_d$ satisfies $\gcd(d,2^{m_r}-1)=1$. If such an obstruction occurs in degree $n$, then $m_r\mid n$, whence $2^{m_r}-1\mid 2^n-1$ and coprimality descends. Conversely, $m_r$ itself works. The smallest qualifying $m_r$ is the first obstruction degree, and it is at most $2\deg R_d$. For a qualifying $m_r$, infinitely many of its multiples remain permutation degrees. For example, take $n=m_r(1+k\varphi(d))$ for $k\ge 0$. Euler's theorem gives $2^n\equiv 2^{m_r}\pmod d$. The six transforms of any extra root used in W23's existing `OneFiberTen.lean` give at least ten points in the derivative-one fiber at each such degree.

For an exact cardinality, if $c_r$ is the number of distinct irreducible factors of degree $r$ in $R_d$, the number of points is $4+\sum_{r\mid n}r c_r$ for every positive even $n$. Repeated factors contribute once. For a factor of degree $r$ which fails the coprimality test, no even permutation degree that is a multiple of $r$ is possible.

## Computation through exponent 1023

Among the 340 odd $d$ with $1<d\le 1023$ and $3\nmid d$, 320 have an obstruction in this fiber at a permutation degree. For the following twenty exponents, the fiber contains exactly four points in every even permutation degree.

```
5 7 13 73 115 119 145 175 187 215 245 325 329 371 455 545 595 665 805 847
```

Only $5,7,13$ have no geometric extra root. For $d=115$, the residual consists of three irreducible factors of degree 36. An extension containing any extra root has $4\mid n$, so $5\mid 2^n-1$ and $115$ fails to be a unit. In the other direction, $d=475$ first has an extra root at even permutation degree 366, with precisely 370 inputs in the fiber. A search restricted to moderate extension degrees would miss this obstruction.

`one_fiber.py` computes the first compatible even degree and exact cardinality from binary polynomial gcds. `verify_periods.py` independently constructs the difference polynomial by binomial coefficients and factors it by degree, repeatedly removing multiplicities. It checks the full set of degrees for every exponent, the least compatible degree for each of the 320 successes, and the reported cardinalities. `period-verification.json` gives the residual degree spectra for the twenty remaining exponents, with the number of distinct factors at each degree. Run both scripts without external Python dependencies.

```sh
python3 one_fiber.py --limit 1023 > one-fiber-1023.json
python3 verify_periods.py > period-verification.json
```

The census and the field-theoretic criterion concern the output one at increment one. Four points there leave open larger fibers at other outputs and do not establish differential uniformity four. The unrestricted upper bounds in the full conjecture remain open.
