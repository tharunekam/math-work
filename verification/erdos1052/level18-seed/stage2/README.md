# Prime divisors of the level-18 cofactors

Put $A=53^{2^{18}}$, $N=(A+1)/2$, and $T=A(A-1)+1$. Suppose $n$ is unitary perfect and 53 is its unique repeated odd prime. If $v_{53}(n)/2^{18}$ is an odd integer, then $N$ divides $n$. If $v_{53}(n)/(3\cdot2^{18})$ is an odd integer, both $N$ and $T$ divide $n$. Indeed $A^3+1=(A+1)T$, and the whole odd factors of the relevant unitary component divide $2n$ and hence $n$.

## Why each cofactor must split

At an ordinary odd prime $p\mid n$, the unitary component is $p+1$. Every odd prime divisor of $p+1$ therefore divides $n$. If the same ordinary odd prime occurs twice in one component or in two distinct components, its square divides $2n$.

- If $67\mid n$, then $17\mid 68$ forces $17\mid n$ and $3^2\mid18$ gives a contradiction.
- If $1747\mid n$, then $1748=4\cdot19\cdot23$ forces 19 and 23 into $n$. Then $5\mid20$ forces 5 into $n$. Both $5+1$ and $23+1$ supply 3.

Repeated squaring gives $A\equiv131\bmod134$ and $A\equiv1193\bmod1747$. Consequently $67\mid N+1$ and $1747\mid T+1$. If either supplied cofactor were prime, it would force the corresponding forbidden divisor into $n$.

The cofactors are coprime. Each common divisor divides both $A+1$ and $T=(A+1)(A-2)+3$, so it divides 3. But $A\equiv1\bmod3$, giving $3\nmid N$. Both cofactors are odd, greater than one and coprime to 53. Under these hypotheses their prime factorizations are squarefree. The pure case therefore requires **at least two distinct prime divisors of $N$**. The triple case requires **at least four distinct prime divisors across $N$ and $T$**. The earlier finite search puts each above 786,432,000,000,001. [Earlier search and commands](../README.md)

For $A_k=53^{2^k}$, the pure successor is divisible by 67 whenever $k=8+10s$. The triple successor is divisible by 1747 whenever $k=18+48s$. Both hold at $k=18+240s$ for every natural $s$. The proof checks one period of repeated squaring and uses induction to propagate it.

## Second-stage search

Let $E=2^{64}\operatorname{lcm}(1,3,5,\ldots,4095)$. For every prime $4096<\ell\le16384$, the native calculation gives $\gcd(2^{E\ell}-1,N)=1$. It checked 1,336 primes in 21 batches. The positive control recovers 8,423 at $\ell=4,211$. Separate controls exercise batch splitting and the whole-modulus case. No prime $p\mid N$ can have $p-1\mid E\ell$ for a tested $\ell$. A prime factor of $N$ has yet to be identified. [GMP source](stage2.cpp) · [Run and controls](receipt.json)

## Lean verification

- [SeedResidues.lean](SeedResidues.lean) proves both numerical congruences and derives the contradictions from ordinary-prime successor rules.
- [SeedCofactorRoots.lean](SeedCofactorRoots.lean) proves the two cofactor divisibility identities.
- [FourFactors.lean](FourFactors.lean) proves coprimality and extracts four pairwise distinct factors from the two squarefree lists of proper factors.
- [PeriodicSeeds.lean](PeriodicSeeds.lean) proves the two arithmetic progressions.
- [SeedComposite.lean](SeedComposite.lean) applies the unitary-perfect definitions and canonical divisibility lemmas to conditional compositeness. The branch ledger tracks its full Mathlib replay.

The registered level-18 bound remains open when the cofactors split. Neither factor count bounds the exponent of 2 in $n$.
