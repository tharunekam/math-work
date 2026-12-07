# The two unresolved cyclotomic cofactors

Let C be the 466-digit cofactor of 3¹⁰²⁴ + 1 obtained after division by (2 × 59393 × 448524289 × 847036417). Let D be the 963-digit cofactor of 3²⁰⁴⁸ + 1 after division by (2 × 790529 × 524455937).

For every positive multiple of eight k, if N = k⁴ + 1 divides 3⁴⁰⁹⁶ − 1, at least one of gcd(N,C) and gcd(N,D) is a nontrivial proper factor of the corresponding cofactor. If N divides 3²⁰⁴⁸ − 1, 1 < gcd(N,C) < C. This also applies to any unrestricted Fermat witness of exact base-three order 2048 or 4096, since that order dividing k⁴ forces 8 ∣ k.

The two unedited public FactorDB responses supply the candidate factorizations. The verifier checks every new small prime by trial division, reconstructs each product, tests pairwise coprimality, and proves both residual cofactors composite by a base-two Fermat failure. The source records had status `CF` on December 7, 2026. [FactorDB 1024+](https://factordb.com/index.php?id=1000000000045121048) · [FactorDB 2048+](https://factordb.com/index.php?id=1000000000045122072)

Run `python3 -B upper/upper.py` from the directory containing `upper` and `packet`. The replay certifies the lower layers first. For each upper layer it enumerates every product of eligible primes, including or omitting each unresolved cofactor whole. Pairing inverse residues modulo 65536 through two smaller tables covers all 2²⁸ products for exponent 4096. All 65,536 candidates of residue 1 or 4097 are checked by two integer square roots and exact fourth powering. None is k⁴ + 1 with k > 0. If a divisor N shared only 1 or the whole cofactor with each of C and D, pairwise coprimality would put N in this list. Hence the claimed proper gcd.
