# Twelve excluded dyadic valuations of the repeated-53 exponent

Let $n$ be unitary perfect with 53 as its only repeated odd prime. Suppose every odd prime divisor $p$ outside $\{3,5,53\}$ satisfies $p\equiv1\pmod3$ and $p\not\equiv4\pmod5$. If $e=v_{53}(n)$, then

$$
v_2(e)\notin\{19,20,21,29,32,34,36,38,40,43,45,49\}.
$$

Each row supplies a prime $q$ for which $53^{2^k}\equiv-1\pmod q$. If $v_2(e)=k$, raising this congruence to the odd exponent $e/2^k$ gives $q\mid 53^e+1$. The unitary divisor identity gives $53^e+1\mid2n$, so the odd prime $q$ divides $n$. If the row has a further prime $r$, then $r\mid q+1$. Since $q$ is simple and odd, $q+1\mid2n$, making $r$ another divisor of $n$. Iterating along a listed chain contradicts the residue condition on its last prime.

| $k$ | First forced prime $q$ | Additional forced primes in order | Final residues modulo 3, 5 |
|---:|---:|---|---|
| 19 | 78137786369 | | 2, 4 |
| 20 | 815611772929 | | 1, 4 |
| 21 | 534639542273 | | 2, 3 |
| 29 | 75161927681 | | 2, 1 |
| 32 | 3221225472001 | 1610612736001, 37, 19 | 1, 4 |
| 34 | 12232066859009 | | 2, 4 |
| 36 | 2754276627578881 | 2099 | 2, 4 |
| 38 | 425583017960931329 | | 2, 4 |
| 40 | 6597069766657 | 46004029 | 1, 4 |
| 43 | 7664123811180052481 | | 2, 1 |
| 45 | 50524758319562753 | | 2, 3 |
| 49 | 1449033180106457089 | | 1, 4 |

Run `python3 verify_seed_levels.py` to regenerate `receipts.json`. The verifier checks every seed congruence, every chain edge and each terminal residue. For each large prime $q$, it verifies the full factorization of $q-1$ by trial division of its small factors, along with a generator whose multiplicative order modulo $q$ is $q-1$. This is a deterministic Lucas primality certificate.

The Lean sources state the certificate first for an abstract set of odd primes and then for the prime divisors of an actual unitary perfect number. Their modular-power and Lucas routines adapt Ojus Singhal’s canonical repeated-53 reduction at blob `62df27658fd5c07e046fa9f7d20d6fa6e48c7708`. The two witnesses at levels 19 and 20 are due to @betaww, who posted both in November. [Earlier certificates for 19 and 20](https://github.com/lefttosolve2/open-math-agents/pull/89869)

Combining the earlier split at 18, the exclusion at 22 and the first three rows of this table gives $v_2(e)=18$ or $v_2(e)\ge23$ under the additional hypotheses of the canonical `v53_restrictions`. The other nine rows exclude isolated levels above 23. `Unitary53Classification.lean` states the combined conclusion. [Audit of canonical and pending work](PRIOR-ART-AND-TARGETS.md)
