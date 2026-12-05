# Every fixed positive three-bit exponent apart from 13

For $b=1+2^i+2^j$ with $0<i<j$ and $b\ne13$, put $T=b-3$. On $\mathbb F_{2^n}$ for even $n$ the map $x\mapsto x^b$ has a derivative fibre of size at least six whenever

$$2^{n/2}\ge 2T^2(2T-3)+23.$$

This includes exponents that may fail to be permutations. Every reciprocal class of a unit exponent and every binary Frobenius rotation has the same differential uniformity. The exceptional integer $13=2^4-2^2+1$ is the Kasami exponent with parameter two.

Indeed $b-1=2^i r$ with $r=1+2^{j-i}$. If $j-i\ge2$, then $r\ge5$ and $2^{j-i}$ inverts $\mu_r$. Hence every finite critical reciprocal pair is isolated and the [positive-integer critical-value theorem](POSITIVE-INTEGER-CRITICAL-VALUES.md) applies. If $j-i=1$ and $i\ge4$ is even, use its separate $r=3$ case. The only other even $i$ is two, giving $b=13$.

For adjacent upper bits with odd $i$, the [trace-valuation theorem](POSITIVE-VALUATION-OBSTRUCTION.md) for the reciprocal exponent $1/b$ gives eventual six-input witnesses whenever $b$ is a unit, since $\gcd(n,i)\ne2$. In particular this holds for all sufficiently large prime half-degrees. Indeed $b=1+3\cdot2^i$ is not divisible by three, and no fixed order of two greater than two can divide $2p$ for arbitrarily large primes $p$. Inversion and normalization of the input difference give six-input witnesses for $b$ itself. The residual triple-curve prime descent and genus calculation in the [integer proof](POSITIVE-INTEGER-CRITICAL-VALUES.md) gives the displayed bound on the full actual input curve, where the Hasse–Weil conclusion no longer needs $b$ to be a unit.

For an immediate orbit-counting consequence set $J=\lfloor(n-8)/6\rfloor$. If $J\ge4$, at least

$$\binom{J}{2}-1$$

distinct cyclic orbits of three-bit exponents have differential uniformity at least six. Choose each $1\le i<j\le J$ and discard $i=2,j=3$ (the exponent 13). Since $T\le(3/2)2^j-2$ and $j\ge2$ one has $2T^2(2T-3)+23<16\cdot2^{3j}$, so $n\ge6j+8$ suffices. The cyclic gap from $j$ back to zero is greater than $n/2$ and is the unique longest gap. Its endpoint determines the normalization to lowest bit zero, so these choices do represent distinct cyclic orbits. This quantitative bound covers growing exponents at a given degree without asserting anything about exponents whose three support points are more widely separated.
