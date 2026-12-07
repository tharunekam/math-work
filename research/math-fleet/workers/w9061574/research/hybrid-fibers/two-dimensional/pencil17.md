# A projective pencil of fresh primes at 17

The construction augments both [the eight-diagonal progression](../combined-plus-four.json) and [the two-prime lift](sparse-pair.md) on the same root. Adjoin the congruences on `x` in `pencil17.json` and take `m=x^7`. The pair (1,8) had no fixed divisor from the earlier joint modulus, including 1481 and 1777. Every pair of nonnegative exponents of the form

\[
 (k,l)=(1+617760u,8+617760v)
\]

now has a proper divisor in the 18 new primes, for any positive root with `x^7>1909441`. The full periodic plane contains exponents outside the established cover.

For each prime put `A=2^617760 mod p`, `B=3^617760 mod p`. The prime-to-17 part vanishes. The selected phase is `x^7 2·3^8 ≡−1 mod p` at the anchor. For s=0,…,16 we have `B≠1`, `B^17=1`, and `A=B^s`. Consequently the row labelled s hits exactly `su+v=0 mod 17`. The final prime has `A≠1`, `A^17=1`, `B=1` and hits exactly `u=0 mod17`. Every nonzero vector belongs to precisely one of these lines, and the zero vector belongs to all 18. The argument is equally valid for negative integer parameters when the displayed exponents are nonnegative. Divisors are proper for all sufficiently large roots. The new CRT jointly preserves every prior root congruence.

The 617,760 square tiles the earlier obstruction period 4,324,320 in both directions (ratio seven). Thus it repairs 49 old coarse residue cells, each in full after adjoining a 17-fold finer grid. At least one point, the anchor, was unprotected by any prime dividing the previous modulus. The marker of this construction is a complete pencil of 18 distinct slopes, each assigned a compatible seventh-root phase by CRT. The monomial subgroup orders in all 18 rows divide 10,501,920=17·617,760.

Run `python3 pencil17.py` in this directory. The checker uses only Python's standard library and the prior joint JSON; its coverage loop exhausts 289 children. It additionally checks primality, exact subgroup orders and the canonical CRT representative. This is a reproducible finite-arithmetic proof.
