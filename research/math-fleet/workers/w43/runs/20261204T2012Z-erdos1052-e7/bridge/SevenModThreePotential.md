# Sharper potential for primes congruent to two modulo three

## Status

`SevenModThreePotential.lean` compiled cleanly under Lean 4.33.1 with warnings as errors and both implicit-variable options disabled: 122.118 seconds, peak RSS 4,196,220 KiB. The source is frozen at SHA256 `9bf34eb29aa197c1fe37fcfec9ad39b9a715094c9d3020070f551813a9949f43`. A separate ten-declaration axiom audit exceeded its 240-second wall limit; that failure is retained in `SevenModThreePotential.receipt.json`, and no completed separate audit is claimed. Recursive axiom verification is deferred to the final Strong search soundness theorem, which uses these lemmas. The final soundness audit will run within the same compilation to avoid reloading the large accepted dependency closure. The file imports only the exact accepted ancestor and can be inlined into the parent search module without an import cycle. No exact-target theorem or completed search is claimed here.

## Edge orientation and proof

The accepted `path_bound` API asks for `(1 + 1/c) * beta(p) ≤ beta(c)` when the selected smaller child is `c = g(p)`. Put

- `B(q) = (q+1)/(q-1)`;
- `H(q) = 2(q+1)/(2q-1)`;
- `beta(q) = H(q)` if `q % 3 = 2`, and `B(q)` otherwise.

For `q ≥ 2`, the inequalities `1 + 1/q ≤ H(q) ≤ B(q)` hold, and `H` is decreasing. Thus the ordinary edge uses `beta(p) ≤ B(p)` followed by the existing `B_step`.

For the improved edge, let `c,p` be odd primes with `c ∣ p+1` and `c % 3 = 2`. Their parity implies `2*c ∣ p+1`. The smallest multiplier would give `p = 2*c-1`, which is divisible by 3. Since `c≠2` and `c % 3 = 2`, we have `c≥5`; hence `p≥9` and this cannot be prime. The next possible multiplier gives `4*c ≤ p+1`. Consequently

`(1 + 1/c) * B(p) ≤ (1 + 1/c) * B(4*c-1) = H(c)`.

The Lean draft proves this last inequality directly by positive-denominator multiplication, avoiding any issue with natural subtraction. No assumption about the forest beyond the accepted edge hypotheses is required.

## Search integration

Use `weight` as the potential in `path_bound`. The three-bottom class satisfies `3 ∣ q+1`, so its potential equals `threeWeight q`; use `threeWeight_anti` and `threeWeight_one` for its cardinality bound. Anchored roots and the pure-power-of-two tail can retain the existing upper bound because `weight q ≤ baseWeight q`.

The reserved-capacity argument is compatible with this refinement: the generic frozen `prod_le_reserved_pow` applies with `b = H(w3)` and `d = H(max w3 2097153)`, using the same exact cardinality disjunction. The parent owns the executable weight representation and soundness integration.
