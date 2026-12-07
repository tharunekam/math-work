# Full horizontal lines with compatible divisor phases

For each entry in `packages.json`, let `m` and `A` be its multiplier and modulus. Every integer `z ≥ m` with `z ≡ m (mod A)` has `gcd(z,6)=1`. For every nonnegative horizontal exponent `k` and every nonnegative vertical exponent `l` divisible by the given `D`, the integer `2^k 3^l z+1` is composite.

A row `[p,e,r]` records `2^e = 1 (mod p)`, `3^D = 2^u (mod p)`, and `m 2^r = −1 (mod p)`. Write `l=Dt`. The row covering the horizontal residue `k+ut` gives a proper divisor `p` of the term. Pairwise coprimality of the listed divisors and 6 gives simultaneous CRT consistency. Both explicit packages have zero shear. The asserted minimum vertical increment is for the given divisor set with a single shared horizontal shift. It makes no global optimality claim about other sets or phases.

Run `python3 verify-packages.py` in this directory. The two packages have different CRT constraints and constitute separate multiplier progressions.
