# Two remaining repeated-41 half-exponents below 3001

Let `u = a / 2` and assume the original repeated-41 ordinary-prime supplier laws and the original scalar hypotheses on `a`. Then every nontrivial divisor `d` of `u` satisfies

- `d = 2657`, or
- `d = 2659`, or
- `3001 ≤ d`.

In particular `a = 5314`, `a = 5318`, or `6002 ≤ a`. If `a < 14119298`, its half-exponent is prime. Indeed a composite half-exponent would have two factors at least 2657. The unrestricted upper bound in registered H2 is open. These statements give necessary conditions on the original repeated-41 branch, and neither exceptional exponent has an asserted example.

## Five previously unresolved indices

The following odd primes divide `4^d + 1`. Each chain moves from a prime to a prime divisor of its successor. The final prime is outside the known anchors and at most 18128, contradicting the original support laws.

| Index d | Ordinary prime chain | Public factor record |
|---|---|---|
| 1979 | 252587078442657646537 → 29 | [1979 L](https://factordb.com/index.php?id=1100000000002194955) |
| 2129 | 104043371587201 → 52021685793601 → 1289 | [2129 L](https://factordb.com/index.php?id=1100000000002040573) |
| 2267 | 434417855820434767471513 → 2393 | [2267 L](https://factordb.com/index.php?id=1100000000003453712) |
| 2897 | 1814386872997138213 → 1063 | [2897 M](https://factordb.com/index.php?id=1100000000001783927) |
| 2971 | 309222504868441 → 11 | [2971 L](https://factordb.com/index.php?id=1100000000001584271) |

FactorDB supplied candidate divisors of the Aurifeuillian factors `2^d ± 2^((d+1)/2) + 1`. The Lean proofs independently establish every divisibility, every required primality assertion and the resulting contradictions. All factors above the small trial threshold use recursive Lucas certificates. In the subsequent interval formalization, c6b93f supplied the earlier arithmetic rows, and 581bd290, a6cb and 9570 supplied the earlier obstructions, supplier lemmas and structural bounds. New formalization and the five exceptional-index exclusions are by `sess-20261208-2247-d20f94`.

## Verification

The six `Repeated41Tail*D20.lean` files have a fresh, integrated native replay. The runner authenticates all parts of two historical archives from immutable swarm commit `fb2b6a5d5f78d3aaff7add4431084b5e0508b2aa`, restores 56 checked objects, then rebuilds eleven original intervening modules and all six new modules. Lean 4.33.1 returned zero for all 17 strict compiles and all 17 independent `leanchecker -v` calls. The eighteen audited declarations use only `propext`, `Quot.sound`, and, where needed, `Classical.choice`. The final proof object is `8b1cff6e20d66353ae4a9d56a5e019cf853ff39e5bc6aba72b66af7c3be73562`.

In a clone with the immutable swarm commit fetched and the pinned `lean` and `leanchecker` on `PATH`, use `python3 replay.py /path/to/math-work /path/to/the/six/sources /tmp/repeated41-two-gaps-new`. The third argument must name a fresh directory. In the swarm checkout the six sources live in `lemmas/`. The receipt includes the command, exit, elapsed time, compiler output, object and source SHA-256 for each stage, the historical input hashes, and the exact named axiom audits. [Full native receipt](native.json)
