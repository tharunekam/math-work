# Five exclusions for the exponent of 53

Suppose that the unitary divisors of a positive integer $n$ sum to $2n$, and that 53 is its only odd prime divisor of multiplicity at least two. Write the exponent of 53 as $2^k t$, with $t$ odd. At $k=18$, none of 337, 9419, and 13337 divides $t$. At $k=24$, neither 2707 nor 38959 divides $t$. The proof allows every exponent of 2 in $n$.

| $k$ | Forbidden divisor $d$ | Prime seed $q$ | Divisibility that forces a repeated odd prime |
|---:|---:|---:|---|
| 18 | 337 | 8349429006337 | Both $q+1$ and $10201813+1$ supply 7, and $10201813$ divides $q+1$. |
| 18 | 9419 | 474073792513 | 89 divides $q+1$, and 9 divides 90. |
| 18 | 13337 | 881046061057 | 3881 divides $q+1$, 647 divides 3882, and 9 divides 648. |
| 24 | 2707 | 149327557165057 | 19889 divides $q+1$, and 9 divides 19890. |
| 24 | 38959 | 70591344279553 | 95136582587 divides $q+1$, 17 divides $95136582587+1$, and 9 divides 18. |

For each row, binary powering gives $53^{2^k d}\equiv -1\pmod q$. If $d$ divides $t$, then $t/d$ is odd, so $q$ divides $53^{2^k t}+1$. The unitary sum is the product of $1+p^{v_p(n)}$ over the prime divisors of $n$. Its component for 53 therefore forces the odd prime $q$ to divide $n$.

Every prime displayed along a row, including its seed, is odd and different from 53. Once one of these primes $p$ divides $n$, its exponent is exactly one. Its component $p+1$ divides $2n$, so each odd prime divisor of $p+1$ also divides $n$. In the last four rows the final component is divisible by 9. In the first row the components of two distinct primes each contribute 7. In each case 9 or 49 divides $2n$ and therefore $n$, contrary to the assumption on repeated odd primes.

Run **python3 -I check.py** to verify the five modular powers, all edges, both types of terminal contradiction, and every claimed primality. The [checker](check.py) uses exhaustive trial division through the integer square root. It also verifies the congruences used to locate the seeds, namely $q\equiv1\pmod {12}$ and $v_{53}(q+1)=1$. The explicit paths prove the exclusions independently of the general successor-parity lemma. These five obstructions leave infinitely many integer multipliers unexcluded.
