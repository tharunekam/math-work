# Exact rational-scale search on the first admissible multiplicative ranks

For a reduced positive ratio $b/a>1$, write $d=b^3-a^3$. Two primitive pairs can be scaled by independent positive rational factors to attain the same cubic gap precisely when $d_1/d_2$ is a rational cube. This condition allows numerator and denominator sizes and relative scales of the actual roots to be unbounded. A qualifying triple gives a genuine six-root strip after scaling.

The catalog contains every coprime pair using at most three of the primes 2, 3, 5, 7, 11, 13 and 17, with exponents at most 32. It also contains the pairs using exactly four of those primes, with exponents at most 8. The allocation of primes between numerator and denominator is arbitrary and can vary independently between the three pairs in a strip. This is a bound on the reduced *ratios* only. The extended catalog has 5,777,632 pairs. The three-prime subcatalog has 4,630,752.

**Result.** The three-prime subcatalog has zero triple classes. In the extended catalog exactly one rational cube class has three representations. Even its three primitive gaps are already equal:
$$15^3-2^3=16^3-9^3=34^3-33^3=3367.$$
Thus the only qualifying strip up to scale and ordering is the one with columns $(2,9,33)$ and $(15,16,34)$. The [unbounded lower bound on the denominator](../joint-denominator/README.md) applies to every new positive rational completion of this strip.

No grid can have two qualifying directions, where a direction is an unordered choice of two rows or of two columns in the additive arrangement. For two qualifying directions on the same axis the shared column would have to agree in scale and type on both copies of the strip, or be simultaneously proportional to the two distinct column shapes. The former repeats the other column; the latter is impossible. For two perpendicular qualifying directions at least one pair in the lower column $(2,9,33)$ would have to have ratio $15/2$, $16/9$, or $34/33$. None does. The same argument applies after transposition.

## Verification

The program enumerates positive exponents on every selected support and assigns each prime to exactly one endpoint. Keeping $a<b$ removes the orientation duplication. For each gap and 24 primes $\ell=1\bmod3$ it records $v_\ell(d)\bmod3$ and the cubic residue class of the nonzero unit $d/\ell^{v_\ell(d)}$. The resulting labels are invariants of a rational cube class. Two counting bitsets only discard candidates whose hash locations had fewer than three hits, which cannot discard a true triple. Each retained full fingerprint bucket is then split by exact arithmetic: for $g=\gcd(d_1,d_2)$, both $d_1/g$ and $d_2/g$ must be integer cubes. The program computes their cube roots by integer Newton iteration and cubes them back. Hash collisions therefore do not add or remove exact solutions. The larger run kept 554,620 pairs after the bitset filter. Exactly one full fingerprint bucket had at least three entries and it was the class displayed above.

Run **node cube-classes.js** and **node cube-classes.js --three-only**. The exact outputs are [classes.json](classes.json) and [three-only.json](three-only.json). The extra fourPrimeBound field is zero in the parameterized three-only mode. **node join-grids.js classes.json** checks rational alignments between surviving strips. A separate small control over primes 2, 3, 5 at exponent bound 8 compared all 3,014,740 unordered combinations of primitive pairs directly by gcd and cube roots. It found precisely the double classes represented by gaps 37, 91, 721 and 3367, and no triple.

The [separate support scan](common-support.js) covers exponents up to 64 on each of 35 fixed triples of the first seven primes, with the relative scales restricted to that support. It makes 37,567,040 pair visits across supports. It finds the same four double classes only for $\{2,3,5\}$ and no triple for any support. [Per-support receipts](common-support.json).

Every bound, including the restriction on ratios and the optional relative-scale restriction in the second scan, is part of the stated result. None is a bound on unrestricted cube squares.
