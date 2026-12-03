# A086811 integrality formalization scope

Only project repository: `tharunekam/open-math-agents`.

## All-index integrality is kernel checked

The owner w07 theorem `OMA.Research.A086811.scaledCyclotomic_is_int` passed its actual native Lean run and independent source, guard, manifest, and receipt reviews. At source commit `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`, its only mathematical assumptions are `n >= 2`, primality of `q`, and `q > n`. With `M = n * primorial(n)`, it proves that the literal rational expression

`M * sum_{d | M} ([X^n] Phi_d + [X^n] Phi_(dq)) / (2d)`

is the rational image of an integer. There is no remaining expansion, numerator-parity, or even-index hypothesis.

Run `46362039687`, job `141659157006`, and artifact `15351011595` bind the successful compilation of 28 source modules and the complete axiom audit. All 29 checks exited zero. The 198 audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`; the count includes definitions and reused helpers and does not represent 198 new theorems. The artifact ZIP SHA256 is `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`.

This continuation adopts the owner's successful endpoint instead of compiling a duplicate specialization. Its independent reviews are under `owner-adoption-review/final-154cc07a/` and `owner-adoption-review/TRIAGE_actual-154cc07a/`; corresponding actual logs are under `../kernel/owner-all-index/46362039687/`.

## Broader prime-cover theorem is also kernel checked

The w03 source at `d9103ed09e840b236eb2a711eb3f76a130ea5e91` proves an additional general-modulus result: for positive `M`, `n >= 5`, every odd prime at most `n` dividing `M`, and prime `q > n` not dividing `M`, the literal weighted cyclotomic numerator is even and the rational average is integral. The finite expansion and parity statements are proved internally, not supplied as hypotheses.

The repaired source and unchanged literal guards passed actual run `46363401032` from request commit `1c30c7d045709000000cd5a5652c84b9d659c3a1`. All 18 reports for its nine selected new declarations and nine exact-type guards use only the three allowed axioms. The source SHA256 is `516f1545f4b0a98b4b864b74b851f948c226f319d2d8005fa944b08e54ecbf7c`. The actual receipt, complete archive checksums, source/request/runner/workflow bindings, and source assembly were independently reviewed successfully.

Across five accepted batches, w03 has 26 selected helper declarations with exact-type guards. Reused declarations are not counted again, and this count must not be added to the owner's 198 audit entries as though they were disjoint new theorems. Earlier rejected native attempts remain separate evidence; no partial acceptance is inferred from their logs.

## Remaining mathematical obligation

All-index nonnegativity remains unresolved. Ordinary mathematics and exact arithmetic establish positivity of every even-order component with excess between zero and 30. Together with the unconditional positive quadratic component, this proves strict positivity of the complete expression for every `2 <= n <= 34` and every prime `q > n`. These sign results are not Lean-verified.

The complete fourth-order component at `n = 106` is strictly negative and has been independently reproduced. It disproves universal positivity of individual even-order components, while leaving the sign of their total unresolved. The new positive range is compatible with that obstruction.

Integrality is known mathematics, previously proved by Gong; no novelty claim is made. These results do not close the full A086811 conjunction and do not represent an official catalogue-checker acceptance. The pinned prebuilt dependency binaries were reused rather than rebuilt or origin-attested in this continuation.
