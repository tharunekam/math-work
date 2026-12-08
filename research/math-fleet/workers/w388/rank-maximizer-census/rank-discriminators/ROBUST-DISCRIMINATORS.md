# Recovering a maximal gap from incomplete or corrupted prime residues

Fix the fourteen ranks and three marked positions in [the single-position classification](RANK-DISCRIMINATORS.md). The input consists of the residue of an actual marked integer modulo each prime in a fixed finite set $Q$. Among pairs having different rank or position, let the distance be the least possible number of unequal observations.

| Required distance | Least product of observed primes | Prime set |
| ---: | ---: | --- |
| 1 | 3,055 | 5, 13, 47 |
| 2 | 295,771 | 7, 29, 31, 47 |
| 3 | 60,971,079 | 3, 13, 29, 31, 37, 47 |
| 4 | 32,673,286,711 | 13, 19, 29, 37, 43, 47, 61 |
| 5 | 67,862,416,498,747 | 13, 19, 29, 31, 37, 43, 47, 61, 67 |

Thus the six primes in the distance-three row recover the rank and position after any single substitution. The nine primes in the last row suffice after two arbitrary substitutions or four erasures. More generally $e$ erroneous entries and $s$ known erasures permit unique recovery whenever $2e+s$ is smaller than the distance. No choice of finitely many prime coordinates guarantees distance six.

## Why the finite test is exact

For two marked congruence systems with different labels, let $D$ consist of the primes fixed in both systems at which the two shifted residues differ. The smallest achievable distance on $Q$ is exactly $|Q\cap D|$. These coordinates always differ. At each remaining prime of $Q$, assign a common residue compatible with both systems. The Chinese remainder theorem, applied separately to each system, gives two positive physical marks realizing these assignments. Positivity and attainment follow from the [physical start theorem](PHYSICAL-STARTS.md).

Consequently a fixed $Q$ has distance at least $d$ precisely when every such $D$ contains at least $d$ members of $Q$. The [enumerator](robust_discriminators.mjs) compares the 42,012 relevant pairs, keeping both orders of cylinders when they carry different roles at one rank. There are 8,476 distinct conflict sets and 308 inclusion-minimal sets. Primes outside their union can be dropped. A smallest set consists of just $29,37,43,47,67$, from the left-endpoint cylinders numbered 2 at rank 27 and 1 at rank 30 (both numbered from zero). This pair gives the obstruction to distance six for every finite $Q$.

For each distance in the table, enumerate the subset of these five primes selected in $Q$, requiring at least $d$ of them. Enumerate the remaining primes in increasing order while the product stays at most the displayed feasible product. Test all 308 requirements. A feasible set ends that branch since appending a prime strictly increases its product. The certificate includes the number of tested prime sets at each distance. These tests cover every smaller squarefree product. Refining a modulus by a further power of one prime does not add an independently observed prime coordinate, and the two physical systems still permit identical refinements at every compatible prime.
