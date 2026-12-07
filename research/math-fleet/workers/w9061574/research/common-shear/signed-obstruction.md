# Signed horizontal shifts

For fixed `d>0` and horizontal shift `u`, every prime supporting a common shear must divide `|2^u−3^d|` if `u≥0` or `2^(−u)3^d−1` if `u<0`. All such primes are coprime to 6. As in the stationary case each prime supplies at most one horizontal class modulo its order of 2. The executable verifies possible orders, bounds all larger unfactored primes, and accounts for overlaps. It first sieves the primes through 10,000. Its small-prime table checks the congruence `3^d=2^u` for every pair in the rectangle, using the full cyclic list of powers of 2 modulo each prime.

The exact receipt in `signed-obstruction.json` excludes all 43,260 combinations `1≤d≤60`, `−360≤u≤360`, allowing arbitrary primes and arbitrary horizontal periods. Equivalently every package whose horizontal period is at most 721 has no vertical common shear in this range of d, since the shear can be reduced modulo the horizontal period. Run `node exclude-shears.mjs 60 360` to reproduce the receipt.
