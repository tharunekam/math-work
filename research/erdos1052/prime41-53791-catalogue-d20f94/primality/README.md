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

## Independent factorial certificate

The largest candidate is 948,794,059,483. Its integer square root is 974,060. The 24 candidates up to this bound pass 7,073 elementary trial divisions. Let $N$ be the product of the other 281 candidates. Multiplying consecutive integers modulo $N$ in blocks of 256 and again in blocks of 1,024 gives the same residue of $974060!$ and its greatest common divisor with $N$ is 1. In a proper factorization of any of those 281 candidates, the smaller factor would be between 2 and 974,060 and would divide both numbers. This Python integer calculation supplies a separate primality check for every catalogue entry. The exact product, residue and list of 24 small entries are in the [factorial receipt](factorial/receipt.json).

```sh
python3 factorial/check.py ../realization.json factorial/receipt.json --check
```

Lean 4.33.1 proves `Erdos1052.Catalogue53791.Factorial.all_305_noProperDivisor` for every member of the original list. Its sole arithmetic input is the preceding `factorial_residue` theorem, which proves the exact residue equality. Both the strict compiler and the independent `leanchecker` accepted both declarations. Each reports exactly `[propext, Quot.sound]`.

The pure Lean proof evaluates 30 consecutive intervals with balanced products. Its first interval uses one binary product of length 32,768. The next three intervals split into groups of at most 1,024 integers. The remaining 26 use the same bounds and a smaller subset of the Lean standard library. A general induction identifies every grouped product with the factorial recurrence. The two endpoint declarations and their axiom reports are in [the final sources](factorial/endpoints) and [the kernel receipt](factorial/kernel-receipt.json). The receipt contains source and object digests, the strict compiler result and a separate kernel replay for every new module. The four earlier source dependencies are recorded separately. [Pinned interval table](https://github.com/tharunekam/math-work/blob/a23f8980433a08c79cf98b843b4a5b002b4f5fb9/research/erdos1052/prime41-53791-catalogue-d20f94/factorial-intervals/factorial-intervals.json)

To reconstruct all 42 modules in an empty directory and replay each with the official compiler and independent checker, run the following with Lean 4.33.1 on PATH. The repository checkout needs the two original source commits used by the commands above. The generated source has UTF-8 encoding and LF line endings across platforms.

```sh
python3 factorial/replay_factorial.py /path/to/math-work /path/to/factorial-intervals.json /tmp/catalogue-factorial --chunk-log 10 --focused-from 4
```

Two workflows exercise the independent factorizations and the factorial proof on separate architectures. The ARM workflow checks the Lucas records against the original Mathlib adapter. The Windows workflow regenerates the same 42 factorial modules using the authenticated native distribution. [ARM Lucas run](https://github.com/tharunekam/math-work/actions/runs/48200232811) · [Windows factorial workflow](https://github.com/tharunekam/math-work/actions/workflows/catalogue-53791-factorial-windows-d20f94.yml)
