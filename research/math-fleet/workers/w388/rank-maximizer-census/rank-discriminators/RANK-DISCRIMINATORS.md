# Recovering the Jacobsthal rank from one position

Let $H(k)$ be the largest gap between consecutive integers coprime to a modulus having exactly $k$ distinct prime factors. Consider the fourteen ranks

`24, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43`.

Mark the left endpoint, centre and right endpoint of each attaining interval with positive left endpoint. A single residue modulo **3055** identifies both the rank and which of these three positions was marked. Among the 3055 classes, 108 occur, and each of the 42 rank-and-position pairs occurs. Thus no integer can serve as a marked position at two different ranks, even when the two maximizing moduli differ. The result also rules out an integer assuming two different roles at one rank.

The minimum modulus depends on what is already known.

| Possible positions | Information recovered | Least positive modulus | Occupied residue classes |
| --- | --- | ---: | ---: |
| Left endpoint | Rank | 611 | 36 |
| Centre | Rank | 119 | 31 |
| Right endpoint | Rank | 611 | 36 |
| Either endpoint | Rank | 1081 | 72 |
| Either endpoint | Rank and side | 1081 | 72 |
| Any of the three positions | Position only | 429 | 79 |
| Any of the three positions | Rank | 3055 | 108 |
| Any of the three positions | Rank and position | 3055 | 108 |

The moduli factor as $119=7\cdot17$, $429=3\cdot11\cdot13$, $611=13\cdot47$, $1081=23\cdot47$, and $3055=5\cdot13\cdot47$. For example, among marked points a residue of 44 modulo 3055 determines a rank-33 left endpoint. Residues 48 and 86 determine a rank-30 centre and rank-40 right endpoint respectively. The [decoder table](rank-discriminators.json) lists every occupied residue. Class membership supplies the rank and position of a point **known to be marked**. The physical occurrence of a specific integer is decided by the full congruence conditions in the [location theorem](PHYSICAL-STARTS.md).

## Proof from the physical classification

The location theorem describes the positive left endpoints by 102 systems of congruences. A system has the form $a\equiv b_p\pmod p$ for distinct primes $p\in S$. Each positive integer satisfying a system realizes an actual attaining interval. This last implication ensures that a collision in the test for a smaller modulus gives genuine marked points.

For an arbitrary positive modulus $M$, reduce this system to the primes in $S$ dividing $M$. Put $d=\prod_{p\in S,\ p\mid M}p$. The possible classes of $a$ modulo $M$ are exactly the residues congruent modulo $d$ to the solution of the reduced system. Indeed every such class lifts by the Chinese remainder theorem to a positive integer satisfying the full system. This argument includes repeated prime factors of $M$.

For each requested role add $0$, $H(k)/2$, or $H(k)$ to those start residues. An integer $M$ distinguishes the requested labels exactly when projections carrying different labels are disjoint. The [verifier](rank_discriminators.mjs) computes these residues from the 102 input systems afresh at every positive $M$ through the reported minimum. It requires a conflicting label at every smaller modulus and disjointness at the minimum. It then reconstructs the full 108-entry lookup table and compares it to the published data.

A separate check uses unordered pairs of distinct ranks. For two systems and two roles, form the list of their shared primes at which the shifted residues differ. A separating modulus must be divisible by some prime in each list. Conversely a product meeting every list separates the ranks. All 32,400 comparisons between different ranks and arbitrary roles give nonempty lists. After removing repeated lists and supersets, 293 requirements remain. Minimizing the product gives $5\cdot13\cdot47$. When both roles are known left endpoints, 3,600 comparisons give 78 minimal requirements and minimum $13\cdot47$. The direct residue verifier also accounts for different roles at the same rank.
