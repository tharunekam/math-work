# How far one must search to force distinct prime divisors in the original two-index problem

For input parity e, look at every admissible shift b=F_s+F_t²≤H, with s,t≥2, F_s or F_t odd, and b of parity opposite e. The first threshold is the least H for which no k odd-prime residue classes can cover all shifts. Equivalently this is the first H for which every n≥H+3 of that parity needs at least k+1 distinct primes to hit all residuals n−b. The second is the least H for which those residuals must have at least k+1 different *least* prime factors. For an arbitrary set-cover problem these are different questions. In the original Fibonacci problem their first separation occurs with k=12 on the even side.

| k | Even n, arbitrary divisors | Even n, least factors | Odd n, arbitrary divisors | Odd n, least factors |
|---:|---:|---:|---:|---:|
| 1 | 5 | 5 | 4 | 4 |
| 2 | 7 | 7 | 6 | 6 |
| 3 | 11 | 11 | 14 | 14 |
| 4 | 35 | 35 | 26 | 26 |
| 5 | 93 | 93 | 98 | 98 |
| 6 | 169 | 169 | 182 | 182 |
| 7 | 449 | 449 | 258 | 258 |
| 8 | 779 | 779 | 546 | 546 |
| 9 | 1177 | 1177 | 1428 | 1428 |
| 10 | 4245 | 4245 | 4012 | 4012 |
| 11 | 7923 | 7923 | 6934 | 6934 |
| 12 | 20825 | 20749 | 28826 | 28826 |

In particular every even n≥20752 needs at least 13 different least prime factors inside the first 20749 shift units; the arbitrary-divisor threshold is 20825. Every odd n≥28829 needs at least 13 of either kind by shift 28826. One explicit even n with only twelve least factors through shift 20748 is 8369471439229190. The cutoff is sharp for arbitrarily large n in each entry.

## Infinitely many inputs attain each exact first prime shift

For every one of the listed thresholds h, including the exceptional 20749, infinitely many original inputs have h as the smallest shift that actually leaves an odd prime. The adjacent certificate gives both an explicit representing index pair at h and a CRT progression for the input. Each smaller admissible shift is divisible away from primality by a listed odd prime. The new shift gives a unit residue modulo the product including 2. Dirichlet in that exact progression gives arbitrarily large primes p, and n=p+h has its first prime witness precisely at h. At each least-factor threshold the separate progression keeps *the entire earlier labeled least-factor list unchanged*. On the even twelve-prime row this latter progression belongs to 20749. The finite and infinite assertions apply to the original arbitrary-index statement.

For example, at the even input 11530118394398934 the first prime occurs at shift 20825, in the pair (11,12), with prime 11530118394378109. Its 90 earlier admissible shifts admit a hitting set of twelve primes but exhibit thirteen different least prime factors. The corresponding first-prime examples for 20749 and 28826 are 84259477663201130 and 1269190654493787. All the listed positive examples are accompanied by every smaller least divisor.

## Exact verification

An odd prime hitting two remaining shifts divides their difference. For the transversal calculation, enumerate these primes and their possible residues. A singleton hit can always be replaced by a fresh prime; when there are at most k unhit shifts the remaining budget suffices. For a negative node, if the sum of the k largest individual column capacities (including singleton choices) is smaller than the number of remaining shifts, no extension can cover. Otherwise try every profitable residue for a chosen prime, as well as omitting it. The predecessor certificate exhibits an actual k-column cover. This computes the sharp threshold over unrestricted prime sizes.

For least factors inspect primes in increasing order. Every shift hit for the first time has that least prime. An empty residue may be chosen only if one exists modulo the current prime. A singleton choice can be dropped if an empty residue is available: following the same later choices leaves at most that one additional singleton. If every residue occurs, branch over them all. Primes too large to hit two shifts can be omitted whenever there are unused residues. This ordered search only needs a separate negative replay for the even threshold 20749; everywhere else the unrestricted negative certificate suffices. On the predecessor side, direct trial division up to every asserted least factor checks the CRT witness without factoring a large number. The independent Python program recomputes all thresholds from the printed upper and lower certificates. These results specify how many divisors suffice locally and where prime witnesses can first occur; A154258 for all individual inputs remains open.
