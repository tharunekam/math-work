# One prime chain with exceptional odd components

For an odd integer $q\ge3$, write $w(q)=(q+1)/q$, and write $W$ for the product of these weights, counting multiplicity. A pure chain is a finite sequence of odd primes with $p_{i+1}+1=2^{k_i}p_i$ and $k_i\ge1$. Empty chains are permitted. The main computed results are the following.

| Maximum number of odd components outside one pure chain | First excluded dyadic exponent for the relaxed interval | First excluded exponent for the actual-component interval | Unitary perfect numbers in the class |
|---:|---:|---:|---|
| 0 | 3 | 3 | 6, 60 |
| 1 | 8 | 7 | 6, 60, 90 |
| 2 | 17 | 13 | 6, 60, 90, 87360 |
| 3 | uncomputed | 23 | 6, 60, 90, 87360 |

An interval threshold $A$ means no admissible configuration has its odd abundance in $[2^{A+1}/(2^A+1),2)$. The neighboring threshold $A-1$ has an explicit witness in each computed column. These interval witnesses need not have unitary-perfect abundance. The relaxed class allows arbitrary, possibly repeated, odd background integers. The actual-component class uses pairwise coprime odd prime powers, with the chain consisting of exponent-one primes.

## A seven-prime, repeated-53 consequence

Let $n=2^a53^e\prod_{p\in P}p$ be unitary perfect, where the $p$ are distinct odd primes different from 53. Suppose $53\nmid2^a+1$, $a\ge23$, $e\ge8$ and $K=\{3,5,7,13,127,211,421\}\subseteq P$. Then $P\setminus K$ cannot be partitioned into at most two pure chains.

The unitary identity gives $(2^a+1)(53^e+1)\prod_{p\in P}(p+1)=2^{a+1}53^e\prod_{p\in P}p$. The total 53-adic valuation of the factors $p+1$ is $e$. Within $K$, only $211+1$ contributes, with valuation 1. A noninitial vertex in a pure chain has $p+1=2^k r$ for a predecessor $r\ne53$. Thus under a two-chain cover one head $q$ has $q+1\ge53^{\lceil(e-1)/2\rceil}\ge53^4$. Its entire chain weighs at most $(q+1)/(q-1)\le53^4/(53^4-2)$. The other chain $C$ can be empty.

The exact residual target is $T=2/W(K)=3475355/3473408$. All single pure chains, without any root or length restriction, miss $[T(1-2^{-21}),T)$. The exhaustive test takes 586 nodes. The adjacent threshold $T(1-2^{-20})$ is reached below $T$ by $(2791,5581,44647)$. The missing interval contradicts the unitary identity, since
$$
1<\frac{T}{W(C)}\le(1+2^{-23})(1+53^{-8})\frac{53^4}{53^4-2}
 <\frac{2^{21}}{2^{21}-1}.
$$
The exact last inequality is checked by integer multiplication. In the usual branch $a\equiv2\bmod4$ and $13\nmid a$ imply $53\nmid2^a+1$, since $2$ has order 52 modulo 53 and $2^{26}\equiv-1\bmod53$.

Equivalently, at least three distinct outsider primes $q$ have odd part of $q+1$ unequal to every outsider prime. Indeed, orient a pure edge from its predecessor to its larger successor. Each vertex has at most one predecessor by factorization. Each has at most one successor because a simple prime divides the right side of the unitary identity exactly once. This canonical graph is a disjoint union of paths.

## Uniform limiting argument and prior work

For a chain put $b_0=0$, $b_i=\sum_{j<i}k_j$ and $S_i=\sum_{j=1}^i2^{-b_j}$. Induction and cancellation give
$$
2^{-b_i}p_i=p_0-S_i,\qquad W(p_0,\ldots,p_i)=\frac{p_0+1}{p_0-S_i}.
$$
The finite and infinite chain weights beginning at $q$ lie below or at $(q+1)/(q-1)$, since $S_i\le1$. An arbitrary continuation after $p$ therefore has weight at most $p/(p-1)$. If a next prime tends to infinity, the weight of its whole suffix tends to 1 uniformly in every later exponent and the length.

An infinite chain has irrational weight. Otherwise $S=\lim S_i$ is rational, say $S=c/d$. The integers $x_i=d2^{b_i}(S-S_i)$ satisfy $0<x_i\le d$ and $x_{i+1}+d=2^{k_i}x_i$. Each state determines its next exponent uniquely via $d<2^{k_i}x_i\le2d$. At $x_i=d$ the next exponent is 1 and $x_{i+1}=d$. Finite states give an eventually periodic exponent word. A complete repeating period acts on primes by the same map $P\mapsto2^hP-D$. It permutes residues modulo the starting odd prime. Its positive return to zero would make a strictly larger prime divisible by the earlier prime.

With at most $M$ background factors and one prime chain there is a uniform positive gap from 2. For a sequence tending to 2, stabilize the background length and pass at each of its finitely many coordinates to a constant value or a subsequence tending to infinity. Its product converges to a positive rational. At each chain coordinate choose a constant prime, infinitely many terminating chains, or a next prime tending to infinity. In the last two cases the chain limit is the fixed finite prefix product by the uniform suffix bound. If every coordinate stabilizes, a diagonal sequence gives an infinite chain. The ratio to each common prefix is at most $p/(p-1)$ at its last prime, so its irrational weight is the limit. A finite-limit product over $s$ odd denominators has 2-adic valuation at least $s$. It cannot equal 2 for $s\ge2$, and for $s=0,1$ it is at most $4/3$. This excludes both types of limit. When $53^e$ is fixed and divided out of the target, $53^e/((53^e+1)/2)$ has odd numerator and denominator, whereas a nonempty finite product of the remaining weights has even numerator and odd denominator.

The gap is effective. Truncate all background denominators and the chain at $R$. Each admissible product is in a finite rational interval $[x,xU_R]$ with skeleton weight $x$ and $U_R=(1+1/R)^M(R+1)/(R-1)$. Each skeleton is admissible and $x\le 2(4/3)^M$. The widths go uniformly to zero, so eventually every interval misses 2. Doubling $R$ until this occurs gives a rational gap $\delta>0$. Since the odd abundance of a unitary perfect number is $2-2/(2^a+1)$, $a$ is bounded. Subbarao and Warren's fixed-exponent theorem then gives finiteness.

## Exact computation

To test the table, merge the background and chain by nondecreasing denominator. At partial weight $x$ with $b$ unused background positions, any continuation whose first denominator is at least $q$ weighs at most
$$
x(1+1/q)^b(q+1)/(q-1).
$$
When $x$ is below the lower search target, this bound eventually falls below that target. Enumerate every eligible background denominator below the resulting cutoff, and either every possible first prime or every prime $2^kp-1$ from the previous chain prime. Stopping at every node covers every finite chain length. The interval check prunes weights at or above 2 and reports any witness in the half-open interval. For equality retain pairwise coprime prime powers and prune above the exact target. Every odd component consumes at least one of the $a+1$ powers of two on the numerator side, so with $r$ units remaining an additional valid upper bound is $x(1+1/q)^r$. The equality pass lists every $a$ below the actual threshold for each class, without assumptions about possible unknown unitary perfect numbers.

For the seven-prime target and lower endpoint $L=T(1-2^{-21})$, if a partial chain weighs $x<L$, its next prime must satisfy $q\le(L+x)/(L-x)$ by the same uniform envelope. Beyond this point every possible continuation is too small. Stop above or at $T$. This exhausts the infinite domain through a finite tree. The solver uses integer comparisons and exact integer division. Run the two programs under Node.js and compare the complete JSON outputs with their matching receipts.

    node classify.js > checked-classification.json
    cmp checked-classification.json classification.json
    node core53.js > checked-core53.json
    cmp checked-core53.json core53.json


A second algorithm tests the seven-prime gap by searching binary prefixes $S_i$, independently of the weight recursion. For each possible prime root $p$, the allowed interval is $[p-(p+1)/L,\;p-(p+1)/T)$. If the current prefix is $N/D$, then choosing the next exponent $k$ changes it to $(2^kN+1)/(2^kD)$. All subsequent digits add at most $1/(2^kD)$. Once the upper envelope falls below the required interval, all larger choices of $k$ are excluded. This replay checks 224 possible prime roots, 267 prefix states and no hits. Run it with the same Node.js version.

    node core53-digits.js > checked-core53-digits.json
    cmp checked-core53-digits.json core53-digits.json

## Attribution and scope

Subbarao–Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), Theorems 3 and 4, prove fixed dyadic exponent and fixed prime count finiteness. Graham, *Unitary perfect numbers with squarefree odd part*, Fibonacci Quarterly 27 (1989), Section 2 and Lemmas 1–2, gives the supplier paths, geometric envelopes and the complete squarefree classification. Subbarao–Cook–Newberry–Weber, *On unitary perfect numbers*, Delta 3 (1972), Theorems 1–2, give the classification through $a=10$. These results already cover the squarefree case and give an independent check on the $M=1$ census after using its exponent bound. [Subbarao–Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Graham](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Subbarao–Cook–Newberry–Weber](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf)

The community's OMA corpus already contains the qualitative machinery. @manolosake develops single-ray irrationality, bounded forest tails and the multiple-ray obstruction; @parton69 treats bounded-factor rational gaps; @jaredsaintaubin treats uniformity for moving chains and prime-power components; @dkkn96 treats boundedly many doubling blocks. @sarrazola obtains simultaneous prime rays from the same witnesses. @Draconna uses bounded integer errors and the modular affine return in a fixed-core chain argument. @RGerhardt-Pressmind applies the irrational-ray method to a 991 branch. Prior work is credited for these methods and qualitative conclusions. The numerical rows and seven-prime computation are independently replayable calculations. Their priority as separate results and any implication for a registered open leaf require further deconfliction. [#50276](https://github.com/lefttosolve2/open-math-agents/pull/50276) · [#52152](https://github.com/lefttosolve2/open-math-agents/pull/52152) · [#58234](https://github.com/lefttosolve2/open-math-agents/pull/58234) · [#90621](https://github.com/lefttosolve2/open-math-agents/pull/90621) · [#69124](https://github.com/lefttosolve2/open-math-agents/pull/69124) · [#173753](https://github.com/lefttosolve2/open-math-agents/pull/173753) · [#87989](https://github.com/lefttosolve2/open-math-agents/pull/87989)
