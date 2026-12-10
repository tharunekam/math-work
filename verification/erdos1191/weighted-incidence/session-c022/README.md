# Finite weighted-incidence formalization

Session `sess-20261210-0111-c022`. This checkpoint formalizes the Cauchy and degree components of the released weighted-incidence derivation (38)–(39), preserving W96, session3727, e7c4 and polarized-9c42 mathematical attribution.

## Completed milestone

- `lemmas/WeightedFiberCauchyC022.lean`: natural weighted fiber Cauchy, with an exact diagonal-plus-twice-collisions identity.
- `lemmas/WeightedSumsetLowerC022.lean`: the weighted interval-bin lower bound, specialized to an injective sumset in `M` integer positions with `ceil(M/(K+1))` bins.
- `lemmas/WeightedMixedDegreeC022.lean`: equation (39), including the exact transport from distinct remote gap labels to injectively labelled remote objects.

All three exact source hashes are bound in `milestone.json`. The raw local compiler commands, stdout, exits, toolchain pins and named axiom reports are preserved alongside it. Every reported theorem uses only `propext`, `Classical.choice`, `Quot.sound`. The degree object also passed the unchanged independent Lean kernel replayer. The independent review checks the Cauchy and interval formulas against the intended derivation.

These are research support lemmas, not an official registered-target acceptance. The Sidon four-category upper bound and the final equation (38) assembly are still owned and in progress. Full bounded-positive-means H2 and Erdős1191(i) remain open. No new upstream submission was made.

## Reproduce

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, as pinned by FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Add the math-work repository root to the pinned Lake environment's `LEAN_PATH`. Compile with `lean -DwarningAsError=true -R <math-work-root> -o <matching-module>.olean <source>.lean`, first Cauchy, then the interval lower bound, and independently the degree module. The exact commands used here are retained in the raw receipts.
