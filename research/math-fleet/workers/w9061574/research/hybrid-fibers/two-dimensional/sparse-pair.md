# Two complementary prime fibers on a full-rank exponent lattice

Let the preceding simultaneous eight-diagonal construction have seventh-root progression `X mod M`, as specified in [its certificate](../combined-plus-four.json). Adjoin the two coprime congruences `x=308 mod 1481` and `x=1282 mod 1777`. For every sufficiently large positive root in this extended progression set `m=x^7`. Then at every nonnegative lattice point
\[
(k,l)=(1+37u,7+444u+2220v),\qquad u,v\in\mathbb Z,
\]
the integer `m 2^k 3^l+1` has a proper prime divisor. The corresponding lattice has index 82,140. The anchor (1,7) is outside the seventh-power grid and its old term is coprime to the entire previous progression modulus.

| p | subgroup generator | subgroup order | logs of (2,3) | m mod p | parity of v protected |
|---|---|---|---|---|---|
| 1481 | 3 | 1480 | (1268,1) | 601 | even |
| 1777 | 25 | 888 | (588,829) | 882 | odd |

For both primes the step (37,444) multiplies the monomial by 1, and the step (0,2220) multiplies it by −1. The values of `m 2^1 3^7` at the anchor are respectively −1 and +1. All calculations are in the unit groups, so negative integer parameters cause no problem. Choosing `x^7>1777` makes either divisor proper. CRT preserves every older root congruence.

On the exponent torus of side 15,540 the coset occupies 2,940 cells. Among the 20 primes dividing `gcd(2^15540−1,3^15540−1)`, exactly 11 divide M. Their old fibers cover 1,756 of these cells, the seventh grid covers 60, and their intersection has 46. The new pair saturates all four parity lifts of each of the remaining 1,170 coarse cells, fitting one of the two primes to each child. High-period old primes may already protect individual points in those coarse cells. The coprime anchor certifies genuine gain even against all old prime divisors of M.

Reproduce all integers, exact period pools, subgroup calculations, the CRT, and 11,760 explicit parity lifts with `python3 sparse_pair.py`. The result is a finite arithmetic check and a rank-two infinite-lattice proof, with the full root still open.
