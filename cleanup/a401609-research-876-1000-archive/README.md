# A401609 search archive for indices 876 through 1000

For each of these 125 indices, the December 2, 2026 search recorded one divisor
$d < p_n$ for which GMP 6.3.0 classified $P_n/d-d$ as a probable prime.
Here $p_n$ is the nth prime and $P_n$ is the product of the first $n$
primes. The packet contains zero standalone primality certificates. Whether
A401609 is positive at every index other than 1 and 32 remains unresolved by
this computation. [OEIS A401609](https://oeis.org/A401609)

The [ordered observations](packet/witnesses.csv) give the denominator, candidate
bit length and GMP return value at each index. The [independent review](packet/INDEPENDENT_REVIEW.md)
records the arithmetic checks and the scope of the standalone Lean helper.
The [original handoff](packet/HANDOFF.md) credits the earlier work through index
875. Its ownership, queue and PR observations describe December 2, 2026.

The 22 files in `packet/` preserve the original research bytes.
[SOURCE_MAP.json](SOURCE_MAP.json) maps the paths prepared for the historical
w08 packet to this archive. [RECOVERY.json](RECOVERY.json) records the byte and
Git tree checks performed during recovery.
