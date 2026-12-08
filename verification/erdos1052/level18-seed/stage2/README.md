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

## A large ordinary prime in the next component

The pure cofactor $N$ has a prime divisor $p$ with $v_2(p-1)=19$. Indeed every prime divisor is 1 modulo $2^{19}$, whereas $N$ itself is $1+2^{19}$ modulo $2^{20}$. Write $p-1=2^{19}u$ with $u$ odd. Since $53^{2^{18}}\equiv-1\bmod p$, Euler's criterion gives $(53/p)=-1$. Quadratic reciprocity gives $(p/53)=-1$, so $p$ is neither 1 nor $-1$ modulo 53 (both are squares there). [Earlier residue proof](../ExactOrder.lean)

In the quadratic extension of the field of $p$ elements, let $\alpha=(51+7\sqrt{53})/2$. Its norm is $(51^2-49\cdot53)/4=1$. Frobenius sends $\sqrt{53}$ to $-\sqrt{53}$, so $\alpha^p=\alpha^{-1}$ and $\alpha^{p+1}=1$. For the Lucas sequence with trace 51 and norm one, $V_j=\alpha^j+\alpha^{-j}$ in this field. Hence any multiple $M$ of $p+1$ satisfies $p\mid V_M-2$. [Williams' factorization method](https://mathworld.wolfram.com/WilliamspPlus1FactorizationMethod.html)

Put $L=\operatorname{lcm}(1,\ldots,4096)$. The full-modulus native stage I gives $\gcd(V_L-2,N)=1$. The second stage tests every prime $4096<\ell\le 16384$. With stride 210, 1,336 primes require 1,014 distinct trace differences across 16 batches. Every batch gcd was 1. A separate program evaluated the original linear recurrence through index 16,381 and independently tested every prime index by trial division. Its 21 batch gcds were also 1. The identity behind a difference is

$$
(V_m-V_j)^2=(V_{m+j}-2)(V_{m-j}-2).
$$

Using $V_k(V_L(51))=V_{kL}(51)$, this excludes $p+1\mid L\ell$ for every tested $\ell$. [Stage I and controls](lucas-plus-receipt.json) · [Stage II source](lucas-stage2.cpp) · [Independent linear replay](lucas-stage2-direct.cpp) · [Stage II receipt](lucas-stage2-receipt.json) · [Kernel proof of the trace identity](LucasStageTwoIdentity.lean)

Under the unitary-perfect hypotheses, $p$ is ordinary and $p+1$ divides $2n$. Also $v_2(p+1)=1$ and $53\nmid p+1$. Thus $p+1$ is squarefree. If all its prime divisors were at most 4,096 it would divide $L$. If just one prime $\ell$ exceeded 4,096 and that prime were at most 16,384, it would divide $L\ell$. Consequently this particular seed supplies **an ordinary prime above 16,384, or at least two distinct ordinary primes above 4,096**. This statement identifies sizes of prime factors of $p+1$; the value of $p$ remains unknown. [Squarefree product argument](SmoothChildAlternative.lean) · [Kernel receipt](smooth-child-receipt.json)

The independent Lean kernel computation at bound 64 agrees with a second quadratic-algebra implementation on the entire modulus. [Lean source](LucasBound.lean) · [Bound-64 receipt](lucas-bound64-receipt.json)

To reproduce both stages, compile each C++ source with the flags in its receipt. Run the first program with the arguments below. The stage-I trace has SHA-256 189fe2a399e12a8505200e9bf7aa8674644af0ff78d4be164f5150e8576fabce as a lowercase hexadecimal file with one trailing newline.

~~~sh
./lucas-plus --export-stage1 lucas4096.hex
./lucas-stage2 lucas4096.hex
~~~

## The remaining odd factor of a prime successor

Let $U=53^{786432}+1$. For any divisor $q>1$ of $U$ with $q\equiv1\pmod{524288}$, write $q+1=2c\,53^s$. This includes the choice of $s$ that removes all powers of 53. Then $c\equiv1\pmod4$. Since $53^{1572864}\equiv1\pmod q$ and $2c\,53^s\equiv1\pmod q$, raising the latter congruence to the same exponent gives $q\mid(2c)^{1572864}-1$. Thus a gcd of 1 with $U$ rules out that value of $c$ simultaneously for both level-18 cofactors. When $q\equiv1\pmod3$, the proof also gives $c\equiv1\pmod{24}$ for even $s$ and $c\equiv5\pmod{24}$ for odd $s$. [General Lean proof](ResidualCofactor.lean) · [Kernel and axiom receipt](ResidualCofactor.receipt.json)

Two GMP programs checked all 257 integers $c\equiv1\pmod4$ from 1 to 1,025. One used modular exponentiation. The other formed each full integer power before reducing. All 33 batch gcds were 1 and the batch fingerprints agreed. Therefore **$c>1025$**. The result bounds the product left after removing 2 and the chosen power of 53. If the product is composite, its individual prime factors can be smaller. [Modular source](cofactor-residual.cpp) · [Direct source](check-only/direct-cofactor.cpp) · [Exact commands, controls and output](cofactor-residual.json)

Lean 4.33.1 evaluated the same 257 gcds in two kernel computations, covering 1 through 257 and 261 through 1,025 in steps of four. Both numerical tables use no axioms. The combined theorem proves $c>1025$ from the divisor, congruence and factorization hypotheses and uses only Lean's `propext` and `Quot.sound`. Since $c\equiv1\pmod4$, the first remaining candidate is 1,029. [First table](ResidualTable.lean) · [First kernel replay](residual-bound-receipt.json) · [Full bound](ResidualFull.lean) · [Full kernel replay](ResidualFull.receipt.json)

## Valuation of 53 outside the seed primes

Write $e=v_{53}(n)$. Take $m=2^{18}$ in the pure case and $m=3\cdot2^{18}$ in the triple case, with $e/m$ an odd integer. Let $Q$ be the distinct primes of $F=(53^m+1)/2$. The earlier splitting argument gives $|Q|\ge2$ in the pure case and $|Q|\ge4$ in the triple case. Since $F\mid n$ is odd and coprime to 53, it is squarefree. Every $q\in Q$ is $1\bmod 524288$ by the order of 53 modulo $q$. Set $s_q=v_{53}(q+1)$ and write $q+1=2c_q53^{s_q}$. The residual bound gives $c_q\ge1029$, hence $q\ge2057\cdot53^{s_q}$. With $S=\sum_{q\in Q}s_q$ this yields
$
53^m+1=2\prod_{q\in Q}q\ \ge\ 2\cdot2057^{|Q|}\cdot53^S.
$
The inequalities $2\cdot2057^2>53^4+1$ and $2\cdot2057^4>53^7+1$ give $S+5\le m$ in the pure case and $S+8\le m$ in the triple case. [Lean proof of the product bounds](DonorBudget.lean) · [Kernel and axiom receipt](donor-budget-receipt.json)

Let $a=v_2(n)$. Taking the 53-adic valuation in the unitary-perfect identity gives the exact remaining contribution
$
v_{53}(2^a+1)+\sum_{\substack{p\mid n,\ p\text{ odd prime}\\ p\ne53,\ p\notin Q}}v_{53}(p+1)=e-S.
$
Here $53^e+1$ contributes zero to the valuation. The binary component and the ordinary odd primes outside $Q$ must therefore have **combined 53-adic valuation at least $e-m+5$ in the pure case and $e-m+8$ in the triple case**. The combined Lean theorem derives these bounds from the divisor conditions, the finite factorization and the valuation balance above. A uniform upper bound on the outside contribution remains open. Several powers of 53 can come from a single prime. [Combined theorem](Level18Donors.lean) · [Verification receipt](level18-donors-receipt.json)

## Lean verification

The [consolidated kernel receipt](kernel-receipt.json) records 35 declarations across ten modules checked at exact commit e54983eccddf4405b0d234a5fedc636c365ee3d9. [Separate prime-divisor receipt](seed-prime-divisor-receipt.json) · [Gcd receipt](seed-gcd-lean-receipt.json)

- [SeedResidues.lean](SeedResidues.lean) proves both numerical congruences and derives the contradictions from ordinary-prime successor rules.
- [SeedCofactorRoots.lean](SeedCofactorRoots.lean) proves the two cofactor divisibility identities.
- [FourFactors.lean](FourFactors.lean) proves coprimality and extracts four pairwise distinct factors from the two squarefree lists of proper factors.
- [PeriodicSeeds.lean](PeriodicSeeds.lean) proves the two arithmetic progressions.
- [SeedComposite.lean](SeedComposite.lean) applies the unitary-perfect definitions and canonical divisibility lemmas to conditional compositeness. The branch ledger tracks its full Mathlib replay.

The registered level-18 bound remains open when the cofactors split. Neither factor count bounds the exponent of 2 in $n$.
