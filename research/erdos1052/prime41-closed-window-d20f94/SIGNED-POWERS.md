## Signed dyadic shifts in the closed Euler interval

For a natural exponent $v$, a multiplier $h$ equal to 1 or 5, and any integer $z$, the quantity $2^z h 41^v$ is a positive rational. The two endpoints $1-2^{-761}$ and $100006/100000$ are rational as well. The rational order therefore determines exactly which exponents and shifts meet the corresponding real inequalities. The module proves its results for Lean's rational type and signed power operation.

Every integer shift has one of the forms $z=i$ or $z=-(j+1)$ for natural numbers $i,j$. The proof writes the shifted quantity as $(h41^v2^i)/1$ in the first case and as $(h41^v)/2^{j+1}$ in the second. All denominators are positive, so $a/b ≤ c/d$ is equivalent to $ad ≤ cb$, with the same equivalence for strict inequality. Applied to the endpoints $(2^{761}-1)/2^{761}$ and $100006/100000$, this gives the integer predicate already certified for all earlier exponents. A separate identity verifies that the two-case representation equals Lean's $2^z(h41^v)$.

| Multiplier | Exponents tested | Least exponent with a shift in the closed interval | A shift attaining it |
|---:|---|---:|---:|
| 1 | Positive integers | 1,047,649 | −5,612,834 |
| 5 | Nonnegative integers | 806,816 | −4,322,561 |

Both witnesses satisfy the strict inequalities $100005/100000 < 2^z h41^v < 100006/100000$. Earlier exclusions include equality at either endpoint and quantify over every signed integer shift. For multiplier 1 the restriction to positive exponents matters because $v=0,z=0$ gives 1.

## Independent logarithm enclosures

For positive $q>1$, set $y=(q-1)/(q+1)$. Integrating the finite geometric sum for $1/(1-t^2)$ from zero to $y$ bounds the remainder after $N$ terms in $\log q$ by $2 y^{2N+1}/((2N+1)(1-y^2))$. The [exact rational calculation](check-log-series.py) brackets both the numerator logarithm and $\log 2$, then compares the resulting quotient with two adjacent multiples of $10^{-30}$. The [output](receipts/log-series.txt) reports which floors each calculation certifies. The Lean power comparisons and this series calculation independently check the specified numerical values. The separate [Mathlib build](https://github.com/tharunekam/math-work/actions/runs/48184185366) tracks the explicit Lean `Real.log` statement.

## Lean verification

All six modules compiled from an empty directory with warnings treated as errors. The stock `leanchecker` accepted each newly built object. The rational module compiled in 0.613 seconds and its independent replay finished in 0.422 seconds. [Six-module summary](receipts/six-module-receipt.json) · [Complete command and digest record](receipts/six-module-raw.json) · [Separate rational-module replay](receipts/rational-module-receipt.json).
