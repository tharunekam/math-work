# Exact seed multipliers at levels 18 and 24

For each listed level k, consider primes q satisfying q ≡ 1 (mod 3·2^(k+2)) and 53² ∣ q+1. Require also that q divide 53^(2^k·t)+1 for at least one odd positive integer t. The following are exact minima, and the last column describes every natural multiplier giving that prime as a divisor.

| k | Least q | A = 53^(2^k) mod q | Multiplicative order of A | All t |
|---:|---:|---:|---:|---|
| 18 | 210817253377 | 71234147834 | 402102 | t ≡ 201051 (mod 402102) |
| 24 | 3453757685761 | 949399215096 | 34310 | t ≡ 17155 (mod 34310) |

The parent directory proves both endpoint primes are the least primes under the two congruences. Here the witnesses at the half orders establish attainment under the additional seed condition. The last column gives the least positive multiplier and all later ones. These assertions concern arithmetic divisors of the stated powers. They do not assume any unitary-perfect integer realizes an endpoint.

## Proof

ReturnPower.lean proves a binary modular exponentiation recurrence in Lean's core library. OrderDivisors.lean checks that A raised to the full order gives 1 and that its half power gives q−1. Each proper divisor of the proposed order is either at most its square root or has a complementary divisor at most that square root. The two bounded scans account for every positive proper divisor and exclude residue 1 at each.

ReturnTimes.lean uses the Euclidean algorithm to show that two exponents giving 1 also give 1 at their greatest common divisor. The proper-divisor checks therefore exclude every smaller positive period. Distinct exponents within one period give distinct residues. The full-order and half-order values identify precisely the residue class in the table.

SeedReturns.lean proves the equivalences for every natural t, both least-prime statements with an odd multiplier, and the two lower bounds for a witnessing t. Its imports also include the six modules used for the original congruence and endpoint-primality proofs.

## Replay

Use Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. With this directory and its parent in their checked-in locations, run the following from the root of the research branch.

```sh
D=verification/erdos1052/direct-return-bounds/session-2237/odd-multiplier
python "$D/replay-seed-returns.py" --bin "$(lean --print-prefix)/bin" \
  --bounds lemmas/DirectReturnBounds.lean --receipt /tmp/seed-receipt.json
python "$D/seed-orders.py"
```

The first command builds into an empty temporary directory, promotes Lean warnings to errors, checks the final declarations' axioms, and independently replays all ten modules with leanchecker. The second reproduces the modular arithmetic and enumerates the proper divisors using only Python's standard library.
