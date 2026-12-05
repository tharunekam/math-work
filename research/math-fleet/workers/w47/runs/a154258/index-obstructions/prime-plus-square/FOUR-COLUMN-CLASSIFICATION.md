# Four-prime covers of an even Fibonacci-square row outside the class 1 modulo 3

For an even row input z with z≢1 mod 3, at most four distinct odd-prime classes can cover every odd Fibonacci square F_t² only in four cases. The squarefree moduli and residues are

| r | M | primes above 2 | Fibonacci period |
|---:|---:|---|---:|
| 100024 | 139810 | 5, 11, 31, 41 | 120 |
| 42054 | 208010 | 5, 11, 31, 61 | 60 |
| 108494 | 208010 | 5, 11, 31, 61 | 60 |
| 41394 | 275110 | 5, 11, 41, 61 | 120 |

Each whole listed class, even including its members equal to 1 mod 3, contains no prime plus a Fibonacci square. In particular the smallest even modulus admitting such a four-odd-prime obstruction without the column (3,1) is 139810. The classification also applies to any assignment explicitly forbidding (3,1), regardless of z's other residues. The index cutoff 40 is sharp.

**Proof.** The disjoint sets of indices 2, 4, 5, 8, 10, 11, 13, 16 and 7, 23, 25, 26, 29, 32, 35, 37, 40 each need at least four permitted primes. To verify this, partition the indices into up to three groups. Every group of size at least two can only use an odd prime dividing all differences from its first square. Exclude 3 if that square is 1 mod 3, and require distinct representative primes for the groups. Neither set has an assignment. Consequently each of four columns in a cover hits some i in the first set and j in the second. Factoring F_i−F_j and F_i+F_j gives 184 candidate residue classes on 103 primes. Exhausting the eligible indices 2 through 40 leaves four assignments. A spurious assignment (5,1),(7,1),(23,9),(31,25) covers through 39 and fails at 40. Checking the four full Fibonacci periods gives neither a unit residual nor an exceptional possibility p|M equal to the residual. The complete certificate and separate Python verifier are adjacent.

**Pointwise corollary.** For every even z≥F_40²+3 with z≢1 mod 3 outside these four explicitly listed progressions, the first 26 odd Fibonacci squares (indices 2 through 40) already require at least FIVE distinct odd primes to hit all z−F_t². In particular they exhibit at least five different least prime factors. All four exceptional assignments have z≡4 mod 5 and z≡1 mod 11. For the original two-index target any s with F_s≡n mod 2, n−F_s≢1 mod 3, and either n−F_s≢4 mod 5 or n−F_s≢1 mod 11 gives this uniformly bounded 26-square conclusion once n−F_s≥F_40²+3. On any such row at least one odd residual is a unit modulo any integer having at most four odd prime factors. The corollary asserts a divisor condition, and the pointwise prime target remains open.
