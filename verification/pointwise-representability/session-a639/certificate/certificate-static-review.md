# Certificate arithmetic and source review

Session: sess-20261210-0037-a639.
Reviewed source: `lemmas/SunPeelingCertificateA639.lean`, Git blob `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f`, in commit `2882236bd19b53a7b6a36465e176a75ef3558218`.

## Result and scope

All 14 closed or finite-table arithmetic conclusions match independent computation. This review did not run Lean and does not claim Lean acceptance. The generic `checkSegment_append` proof has been reviewed structurally; numerical evaluation does not prove its arbitrary-input statement.

The audit independently regenerated all 575 prime/order rows through 9239 by trial-division primality testing and direct modular iteration, then regenerated the 231-step greedy peeling schedule and all 29 chunk endpoints. Every original numeric literal input is unchanged from the initial certificate blob `3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0`. All 13 unchanged arithmetic helper definitions are textually identical to the initial source. Specializing the generalized checker to the original terminal state reproduces the exact original recursive body, including every guard. Reconstructing the current Python generator's template from the independently obtained data gives exactly the committed Lean source text.

All large arithmetic uses JavaScript BigInt. Only bounded primality, factorization and direct-order iterations use Number; their products stay below 9239² and are exact integers.

## Arithmetic findings

- There are 575 rows, 231 peeled digits, 527 charged constraints and 48 core constraints.
- The 643-digit period equals both the LCM of all row moduli and the product of the 228 initial prime-power coordinates.
- Every full-table modulus is greater than one and divides that period. Every core modulus divides 2,027,025.
- Core axis sizes are 81, 25, 7, 11, 13. Pure-axis losses are 37, 7, 1, 3, 0, leaving lower bounds 44, 18, 6, 8, 13.
- All ten pure rows are retained with multiplicity. In particular modulus 25 appears twice and modulus 11 appears three times.
- The 38 mixed rows have total integer normalized weight 493,473 against product lower bound 494,208. Their deficit is 735, with relative slack 245/164736.
- Each mixed row's integer normalized weight also matches an independent rational computation from its factorization.
- Multiplying 735 by all 231 positive restoration factors gives exactly the displayed 632-digit survivor lower bound, which is positive and no greater than the period.

The JSON report includes each axis loss, all 38 mixed-row weights, exact large integers, the chunk sizes and explicit scope limitations. The adjacent Node.js script reproduces the arithmetic and additionally binds its four input files to their exact Git blobs.

## Source/API review

No definite syntax, API or linter defect was identified after `checkSegment_append`. Exact Lean v4.33.1 source confirms that `List.all_eq_true` and `of_decide_eq_true` have the types used by `every_digit_has_spare`, with no deprecation attributes. The Boolean conjunction is left-associated, matching the two projections in that proof. `core_budget_strict` follows directly from the recorded budget identity.

The source has 40 `decide +kernel` blocks, including the 29 chunks. No `sorry`, `admit`, `native_decide` or `unsafe` token occurs. This is a static observation, not a replacement for the strict compiler, named-axiom audit or fresh kernel replay.

The certificate is a legacy `prelude` file without `module`. Any generated audit that imports it must likewise use legacy mode, or the certificate must first be deliberately migrated and reverified. The review previously identified and reported the generated audit's incompatible `module` header.

Compilation can still reveal resource or elaboration failures. There was no successful full certificate compilation available to this review, and neither the arithmetic audit nor the finite helper work solves registered H2.
