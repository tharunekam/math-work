# Primality of the 305 ordinary-prime catalogue entries

The 53791 catalogue lists ten baseline entries and 295 further entries. This certificate checks the primality of every member. Its largest entry is 948,794,059,483. The input list and its upstream construction are archived in [the catalogue realization](https://github.com/tharunekam/math-work/blob/4e60186097bb43fc61ea8c2b0c0188821a9df1be/research/erdos1052/prime41-53791-catalogue-d20f94/realization.json).

Each Lucas record specifies a candidate $p$, the complete prime-power factorization of $p-1$, and a base with exact multiplicative order $p-1$ modulo $p$. Within a group the checks proceed in increasing order. Every prime factor above 16,384 occurs in an earlier certified record. Smaller factors can be tested by trial division up to their square root. The 20 groups contain 648 records for 617 distinct numbers. The generator verifies the products and modular identities with Python integers. The Lean certificate uses the existing binary modular exponentiation and soundness theorem for the same identities. [Original arithmetic checker](https://github.com/tharunekam/math-work/blob/2a0ec0b82df94306d41d0324bbcd9e2c5cde9a95/lemmas/Repeated41TailPratt.lean) · [Existing Mathlib Lucas theorem adapter](https://github.com/tharunekam/math-work/blob/2a0ec0b82df94306d41d0324bbcd9e2c5cde9a95/research/erdos1052/prime41-tail/candidates/Repeated41TailPrattRegistered.lean)

Run the following from this directory to regenerate the certificate in memory and compare every saved byte. Supply the exact `realization.json` from the link above. Omitting `--check` writes the two generated Lean modules and the input manifest.

```sh
python3 generate_pratt.py ../realization.json . --check
```

`Catalogue53791Pratt.lean` defines `Erdos1052.Catalogue53791.Primality.candidates_checked` under the symbolic Lucas theorem, including checked coverage of the original list. `Catalogue53791Primes.lean` instantiates the previously authored Mathlib proof and states `Erdos1052.Catalogue53791.candidates_noProperDivisor` without an arithmetic hypothesis. Input hashes are in [pratt-inputs.json](pratt-inputs.json). The original sieve, Pratt checker and Mathlib bridge retain their original authorship. The catalogue-specific certificate and independent regeneration are from session `sess-20261208-2247-d20f94`.

For a clean kernel replay, put Lean 4.33.1 and its matching `leanchecker` on PATH and run the following from this directory. The checkout must contain the two pinned math-work commits above. The optional `--grouped` flag checks each of the 20 groups in a separate module. In the pinned Mathlib project, run under `lake env` and add `--with-mathlib` to check the unconditional endpoint as well.

```sh
python3 replay_pratt.py /path/to/math-work /tmp/catalogue-pratt --grouped
```
