# Proportion of admissible exponents in the repeated-53 branch

Let $n$ be a unitary perfect number whose unique repeated odd prime is 53. Suppose $4096$ divides its exponent $e=v_{53}(n)$, and set $u=e/4096$. The twenty dyadic exclusions and the 72 odd-divisor exclusions together leave fewer than one in 256 positive integers as candidates for $u$.

The sieve is periodic in $u$, with period $P$ and exactly $C$ admissible residues in each period.

| Quantity | Value |
| --- | ---: |
| $P$ | 68476198700244587741016694228488304229005364928970752000 |
| $C$ | 266751529458769381359539352455268058752514778409607125 |
| $P-256C$ | 187807158799626112974619999939681188361581656111328000 |

Thus 99.61044635% of positive integer multipliers are excluded. The fraction $C/P$ bounds the upper natural density of multipliers realized by unitary perfect numbers. Each initial interval of length $N$ contains at most $(\lfloor N/P\rfloor+1)C$ candidates. The existence of a unitary perfect number in any surviving class remains open.

## Counting the residue classes

For $s<38$, write $u=2^s t$ with $t$ odd. Its dyadic level at 53 is $k=s+12$. Omit the twenty impossible levels. At each of the six levels with odd-divisor data, exclude the listed divisors of $t$. All remaining multiples of $2^{38}$ form one unrestricted tail. These classes are pairwise disjoint.

Let $D_k$ be the listed odd divisors at level $k$. A surviving row has $a=2^s\mid u$ and forbids divisibility of $u$ by $2a$ and by $ad$ for each $d\in D_k$. Every modulus divides $P=2^{38}\operatorname{lcm}(\bigcup_k D_k)$. Inclusion–exclusion counts a simultaneous requirement $m\mid u$ and $b\mid u$ by replacing $m$ with their least common multiple. A second computation groups the odd divisors by shared prime factors, counts each group's admissible residues directly, and combines the relatively prime group moduli by the Chinese remainder theorem. Both computations agree on every row and on the unrestricted tail.

## Reproduction and attribution

Run **node verify-density.mjs** and compare with **density.json**. The checker reads the two archived integer certificates, verifies both counts row by row and compares the answer with direct enumeration on six initial intervals. Arithmetic uses integers throughout.

The earlier certificates and their contributor credits are in [SQUARE-CHAINS.md](../SQUARE-CHAINS.md) and [ODD-COFACTORS.md](../odd-parts/ODD-COFACTORS.md). This checkpoint records the aggregate count and its native checks. Formal verification of the aggregate bound is pending.
