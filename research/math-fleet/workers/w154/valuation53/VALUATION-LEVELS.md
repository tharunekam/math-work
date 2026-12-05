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

`Repeated53Levels.lean` proves the exclusions from the seed, successor and residue hypotheses. `Unitary53Levels.lean` obtains those hypotheses directly from the canonical unitary-perfect lemmas. The modular-power and Lucas routines adapt the canonical repeated-53 reduction with blob `62df27658fd5c07e046fa9f7d20d6fa6e48c7708`. Its earlier six excluded levels are 13, 14, 15, 16, 17 and 22 under its stated hypotheses. An audit of 110 reductions in the pinned repeated-prime neighborhood `18fb091c41081f8c001d07081bc44c4cf8fa84f1` found no occurrence of these twelve seed primes. Other reductions treat several of the same dyadic levels for repeated primes 23 or 41.
