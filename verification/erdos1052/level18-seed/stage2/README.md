# Prime divisors of the level-18 cofactors

Put $A=53^{2^{18}}$, $N=(A+1)/2$, and $T=A(A-1)+1$. Suppose $n$ is unitary perfect and 53 is its unique repeated odd prime. If $v_{53}(n)/2^{18}$ is an odd integer, then $N$ divides $n$. If $v_{53}(n)/(3\cdot2^{18})$ is an odd integer, both $N$ and $T$ divide $n$. Indeed $A^3+1=(A+1)T$, and the whole odd factors of the relevant unitary component divide $2n$ and hence $n$.

## Why each cofactor must split

At an ordinary odd prime $p\mid n$, the unitary component is $p+1$. Every odd prime divisor of $p+1$ therefore divides $n$. If the same ordinary odd prime occurs twice in one component or in two distinct components, its square divides $2n$.

- If $67\mid n$, then $17\mid 68$ forces $17\mid n$ and $3^2\mid18$ gives a contradiction.
- If $1747\mid n$, then $1748=4\cdot19\cdot23$ forces 19 and 23 into $n$. Then $5\mid20$ forces 5 into $n$. Both $5+1$ and $23+1$ supply 3.

Repeated squaring gives $A\equiv131\bmod134$ and $A\equiv1193\bmod1747$. Consequently $67\mid N+1$ and $1747\mid T+1$. If either supplied cofactor were prime, it would force the corresponding forbidden divisor into $n$.

The cofactors are coprime. Each common divisor divides both $A+1$ and $T=(A+1)(A-2)+3$, so it divides 3. But $A\equiv1\bmod3$, giving $3\nmid N$. Both cofactors are odd, greater than one and coprime to 53. Under these hypotheses their prime factorizations are squarefree. The pure case therefore requires **at least two distinct prime divisors of $N$**. The triple case requires **at least four distinct prime divisors across $N$ and $T$**. The earlier finite search puts each above 786,432,000,000,001. [Earlier search and commands](../README.md)

For $A_k=53^{2^k}$, the pure successor is divisible by 67 whenever $k=8+10s$. The triple successor is divisible by 1747 whenever $k=18+48s$. Both hold at $k=18+240s$ for every natural $s$. The proof checks one period of repeated squaring and uses induction to propagate it.

## Prime divisors of the next component

A separate Lean computation proves the exact integer identity
$$
\gcd(53^{786432}+1,\ 2^{1572864}-1)=1.
$$
If $q>1$ divides the first integer and $q+1=2\cdot53^s$, then $53^{1572864}\equiv1\bmod q$. Raising $2\cdot53^s\equiv1\bmod q$ to the power 1,572,864 would give $2^{1572864}\equiv1\bmod q$, contradicting the gcd. For any such $q\equiv1\bmod4$, Lean proves that $q+1$ has an odd prime divisor different from 53, with primality expressed by the usual divisor characterization. The direct gcd declaration uses no axioms. [Lean gcd and obstruction](SeedGCD.lean) · [Prime-divisor proof](SeedPrimeDivisor.lean) · [Independent GMP and Bézout checks](seed-gcd-receipt.json)

There is also an argument valid at all dyadic levels $k\ge4$. An odd prime seed $q\mid(53^{2^k})^3+1$ satisfies $q\equiv1\bmod 2^{k+1}$. If $q+1=2\cdot53^s$, then $2^k\mid53^s-1$. The exact identity $v_2(53^{2^j}-1)=j+2$ forces $2^{k-2}\mid s$. As $53^{6\cdot2^k}\equiv1\bmod q$, it follows that $53^{24s}\equiv1\bmod q$ and $q\mid 2^{24}-1$. None of the prime factors $3,5,7,13,17,241$ of that number is 1 modulo 32. This gives an ordinary odd successor factor at every such level. The core proof uses Fermat's congruence and Euclid's lemma explicitly. [Order lemma](SeedOrder.lean) · [Exact valuation](Power53Order.lean) · [All-level proof](OrdinarySeedChild.lean) · [Mathlib adapter](PrimeSeedChild.lean)

Distinct seeds each supply a different ordinary child. If two distinct prime components sent the same ordinary prime to the unitary divisor sum, its square would divide $2n$. The same argument separates a child from every seed, since each seed already appears in the component for 53. Thus the pure case forces at least four distinct ordinary odd primes in these two generations and the triple case forces at least eight. [Distinctness and counting proof](SeedExpansion.lean) · [Eight-prime theorem submitted for Mathlib replay](EightOrdinaryPrimes.lean)

## Second-stage search

Let $E=2^{64}\operatorname{lcm}(1,3,5,\ldots,4095)$. For every prime $4096<\ell\le16384$, the native calculation gives $\gcd(2^{E\ell}-1,N)=1$. It checked 1,336 primes in 21 batches. The positive control recovers 8,423 at $\ell=4,211$. Separate controls exercise batch splitting and the whole-modulus case. No prime $p\mid N$ can have $p-1\mid E\ell$ for a tested $\ell$. A prime factor of $N$ has yet to be identified. [GMP source](stage2.cpp) · [Run and controls](receipt.json)

## Lean verification

- [SeedResidues.lean](SeedResidues.lean) proves both numerical congruences and derives the contradictions from ordinary-prime successor rules.
- [SeedCofactorRoots.lean](SeedCofactorRoots.lean) proves the two cofactor divisibility identities.
- [FourFactors.lean](FourFactors.lean) proves coprimality and extracts four pairwise distinct factors from the two squarefree lists of proper factors.
- [PeriodicSeeds.lean](PeriodicSeeds.lean) proves the two arithmetic progressions.
- [SeedComposite.lean](SeedComposite.lean) applies the unitary-perfect definitions and canonical divisibility lemmas to conditional compositeness. The branch ledger tracks its full Mathlib replay.

The registered level-18 bound remains open when the cofactors split. Neither factor count bounds the exponent of 2 in $n$.
