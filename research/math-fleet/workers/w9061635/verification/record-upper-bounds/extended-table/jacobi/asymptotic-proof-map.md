# Prime-prefix asymptotic for Wilson record indices

Write $P_k$ for the product of the first $k$ primes and $a(n)$ for the first positive $m$ with at least $n$ distinct prime divisors of $m(m+1)$. The quantified estimate in `AsymptoticRecords.lean` asserts that for every integer $K≥2$, eventually $2K(a(n)+1)≤P_{n-1}$. Its second declaration gives convergence of $a(n)/P_{n-1}$ to zero.

| Module | Mathematical step |
|---|---|
| OneSidedBlocks | A maximal subset of cardinality divisible by $q$ controls the total negative error in a fiber. |
| PrimeFractionApproximation | For a prime denominator $p>K$, choose $q≤K$ and $0≤b≤q$ such that the absolute value of $q(a/p-b/q)$ lies between $1/p$ and $1/K$. |
| RationalFiber | If no nonempty subset sum lies just above an integer within $1/K$, one $(q,b)$ fiber has reciprocal weight at most $q(1+2/K)$. |
| ForwardSum | There are at most $(K+1)^2$ fibers. A reciprocal mass greater than $(K+1)^2(K+2)$ forces a nonempty subset of the required kind. |
| ForwardDenominator, BoundedMultiplier | Let $M$ be the product of $B$. For $p$ in $B$, choose the numerator as the inverse of $D(M/p)$ modulo $p$. The subset yields an integer $j>0$ with $Kj≤M$ and $jD$ congruent to zero or one modulo each $p$ in $B$. |
| PrimeMassCharacter | Iterate the finite Erdős half-mass estimate, then choose a prime $Q$ congruent to $-1$ modulo $8M$. Quadratic reciprocity gives character $+1$ at 2 and all primes in $B$, and $-1$ at $-1$. |
| CoveredPredecessor, AsymptoticRecords | Remove 2 and $B$ from the first $n-1$ primes to form the support of $D$, eventually including $Q$. The character forces a further prime factor of $jD-1$. Counting the distinct prime factors of $(jD-1)jD$ bounds the first index. |

The registered conjecture concerns equality with the first exact-count index. The asymptotic estimate restricts the position of a first index. The overshoot question remains open. Erdős and Nicolas discuss maximal orders of the adjacent-factor count and record small values in Section 4 of their seminar paper. [Erdős–Nicolas](https://www.renyi.hu/~p_erdos/1980-44.pdf) · [OEIS A059958](https://oeis.org/A059958)

The checker compiles the modules with the upstream record definitions. The run-specific native receipt contains each actual compiler command, stdout, exit status and axiom report, and identifies dependencies blocked by a failed premise.
