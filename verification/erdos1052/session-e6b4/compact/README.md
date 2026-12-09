# Compact cofactor replay recovery

The pinned native replay accepted all 25 modules, all nine original theorem
types and named axiom audits, and all 25 independent kernel replays. The complete
receipt records 53 successful commands and no nonzero exit. Every audited theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Changes

The frozen archive contains two separated defects in
`BinaryCanonicalEndpoints.lean`: the `q = 2` branch of
`forbidden_binary_divisor` and the `q = 53` branch of `arbitrary_binary_gaps`.
The prior harness searched for an adjacent two-line block that occurs zero times
in this file. The repaired harness applies two independently unique, theorem-local
replacements after checking the original file's SHA-256. It transports the
nine-divisibility hypothesis through `q = 2`, and the modulo-53 hypothesis through
`q = 53`. The previously verified cofactor endpoint repair is retained unchanged.

The first native attempt reached the type audit after all 24 mathematical source
modules compiled. Its only diagnostics were 31 unused proof-binder names in the
audit. The harness now prefixes exactly those bound names with an underscore.
Reversing those 31 renamings restores the original audit bytes exactly; the
original audit's nine signatures match the historical original theorem signatures
after whitespace removal and forall formatting. No warning option is disabled.
The full replay was then restarted from the frozen archive.

## Exact scope

The nine existing research endpoints cover all-level coprime prime seeds,
reciprocity divisibility, excluded repeated-53 exponent residues, fresh coprime
obstructions, arbitrarily long progression gaps, and their binary-exponent
counterparts, including the six explicit divisors 67, 139, 193, 373, 409 and 499.
Original authorship remains with the existing credited authors and the be95
implementation. This checkpoint closes the verifier recovery; the registered
classification and uniform H2 bound retain their separate status.

## Evidence

- `compact-receipt.json`: all commands, outputs, timings, source hashes and main
  object hashes; `complete` is true only after every required check succeeds.
- `exact-type-source-binding.json`: original source pins, all nine literal type
  comparisons, and the audit's reversible alpha-renaming check.
- `native-closure.json`: all 150 source and native facet hashes, including each
  `.olean.private` and `.olean.server` file.
- `compact-native-accepted.tar.gz`: those 150 files, the raw receipt and the
  closure manifest. SHA-256: `224bfe0f9c007099c330a3e9fd8e685d8ffd94b6521e8167f98e52f4943182e0`.
- `derived/`: the three derived source files; original archive and manifest remain
  byte-for-byte unchanged at the existing compact packet location.
- `attempt-1/`: the first failed audit receipt and complete log.

The input base is `b4da747f4dee42c5c19ed243a965e9aba01185f1`; the exact locally
modified harness is separately bound by SHA-256
`2bbafb787b2e383737c7068c0eecc1d9151a563a34d1315eb6a8ed0092549fab`. Lean commit is
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, formal-conjectures is
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib is
`0df444a360eaa60ab8c11dca51a86af692955474`.

Update the existing `session-be95/compact/check-compact.py` with this runner.
The exact workflow `.github/workflows/erdos1052-cofactor-r1-direct.yml` watches
that path on `swarm/problem-Erdos1052.erdos_1052`; its automatic Windows replay
uses the same frozen inputs and strict checks.
