# Common divisors of odd-indexed binary sectors

Let r and s be odd natural numbers with gcd(r,s) = 1. The stock Lean module proves that gcd(4^r+1,4^s+1) = 5. Consequently the two natural numbers (4^r+1)/5 and (4^s+1)/5 are coprime. In particular the prime divisors of these two numbers are disjoint, even without a separate hypothesis on 25.

For a common divisor g, squaring 4^r ≡ -1 modulo g gives 16^r ≡ 1 modulo g. The same holds at s. If powers of 16 are one at u and v, they are also one at v mod u, by division with remainder. Euclid's algorithm gives 16^gcd(r,s) ≡ 1, hence g divides 15. The class 4 ≡ 1 modulo 3 excludes 3 from g. Oddness gives 4^r ≡ 4^s ≡ -1 modulo 5. Thus the greatest common divisor is 5. Factoring that common five out of the gcd gives the second assertion.

The module provides `five_dvd`, `sector_gcd`, `stripped_gcd` and `stripped_disjoint` in namespace `Repeated41SectorGCD`.

## Verification

Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) compiled the module with warnings treated as errors. A separate `leanchecker` process replayed the object. The axiom audit used only `propext`, `Classical.choice`, and `Quot.sound`. The receipt records each exit code and the source and object hashes.

To replay from the repository root with the pinned toolchain on PATH, use a fresh temporary directory.

```sh
sector_dir=$(mktemp -d)
cp lemmas/Repeated41SectorGCD.lean "$sector_dir"
cp verification/erdos1052/prime41-tail/sector-count-2333/gcd/AuditSectorGCD.lean "$sector_dir"
cd "$sector_dir"
export LEAN_PATH="$PWD"
lean -j1 -M400 -DElab.async=false -DwarningAsError=true -o Repeated41SectorGCD.olean Repeated41SectorGCD.lean
leanchecker Repeated41SectorGCD
lean -j1 -M400 -DElab.async=false -DwarningAsError=true AuditSectorGCD.lean
```
