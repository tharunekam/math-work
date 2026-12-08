# Ordinary prime vertices in the 263 level-18 routes

The ordered list of multipliers and seeds in `Extended53Routes.rows` agrees definitionally with `ExtendedSeed53.seeds`. Hence every route seed divides the indicated integer `53 ^ (262144 * d) + 1`.

The certificate generator uses the 687 Lucas witnesses in the public JSON and recursively completes the factorizations of primes below 1,000. This gives 833 primality proofs. They cover the 462 distinct vertices that occur in the 263 routes. Each conclusion proves the elementary characterization

```lean
1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
```

The six source files in `support/` prove the Lucas test for this characterization starting from Lean's standard library. Their immutable provenance and hashes are in `support-source.json`. Pinned Mathlib states the equivalence with `Nat.Prime` in `Nat.prime_def` in `Mathlib/Data/Nat/Prime/Defs.lean`.

`Extended53RoutePrimeDomain.ordinary` asserts this primality characterization, distinctness from 2, and distinctness from 53 for every vertex in every route. `Extended53RoutePrimeDomain.exclusions` applies the resulting certificate to any predicate satisfying the successor, square-obstruction, distinct-supplier, and seed-forcing laws. The W154 replay specializes these laws to actual divisibility in a unitary perfect number.

Use the Lean 4.33.1 release at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `lean` and `leanchecker` on the executable path.

```sh
python replay.py /path/to/math-work /tmp/level18-prime-replay
```

Each successful compilation, independent kernel replay, and named audit is recorded in the replay directory. The generated Lean sources can also be inspected there.

The optional `--split-seed` flag divides the private arithmetic computation in `ExtendedSeed53` into 22 independent blocks. Its public arithmetic definitions, literal list of 263 seeds, and public divisibility theorem retain their original Lean text. The generator checks the original source SHA-256 before rendering.
