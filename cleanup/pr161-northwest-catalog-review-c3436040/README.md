# Independent northwest-catalog review and repair support

The source coordinator retains [math-work PR #161](https://github.com/tharunekam/math-work/pull/161), its verification branch and publication work. This independent review is preserved in [PR #168](https://github.com/tharunekam/math-work/pull/168). It creates no competing full-target submission. The separate w30 side-33 A214294 continuation is untouched.

## Actual kernel evidence

| Frozen source | Run | Modules compiled | Axiom reports | Whole request |
| --- | --- | --- | --- | --- |
| `c3436040`, semantics v1 | [47402853204](https://github.com/tharunekam/math-work/actions/runs/47402853204) | 16 / 18 | 147 / 173 | Failed |
| `11d05b8c`, semantics v2 | [47405204447](https://github.com/tharunekam/math-work/actions/runs/47405204447) | 16 / 21 | 147 / 206 | Failed |
| `11d05b8c`, concrete RUP probes | [47405204675](https://github.com/tharunekam/math-work/actions/runs/47405204675) | 8 / 8 | 12 / 12 | Passed |

Every observed axiom report contains only permitted axioms. The two concrete probe theorems use only `propext`. They check the first eight additions and the single addition with the most hints; they do not establish the full trace. All archived sources matched the pinned requests, and the complete ZIPs and raw receipts were independently hashed. The unmodified receipts are preserved here, not reconstructed summaries.

- [Original v1 failure audit](failure-audit-47402853204.json) and [raw receipt](raw-receipt-47402853204.json).
- [V2 terminal audit](semantics-v2-audit-47405204447.json) and [raw receipt](raw-receipt-47405204447.json).
- [Successful probe audit](kernel-probe-audit-47405204675.json) and [raw receipt](raw-receipt-47405204675.json).

The v2 counter and blocker modules reached their 180- and 240-second limits. The decoder had four arithmetic proof errors; incidence retained one unproved list-product membership premise. The numeric model was skipped because incidence failed. There were zero OOM kills. The recorded `memory.max` values are event counts, not peak memory; peak memory was not reported. The two timeout logs do not identify which declaration consumed their budgets.

## Independent mathematical and finite-data review

All 2,017 counter rows and 4,610 signed literals match the generated at-most-three counter in order. All 662 blocker rows and 3,130 signed literals match their pattern selectors in order, including the four long double-pattern clauses. All 1,152 arithmetic tile ranks agree with the actual catalogue order. Full footprints are retained, including the 252 tiles crossing the northwest boundary.

The v2 numeric model uses one physical assignment for incidence, counter, and both blocker families. Its hypotheses retain an actual legal packing, exactly three northwest holes, exclusion from each listed triple, and validity of each supplied incidence primitive. The review found no weakening of these claims. [Exact 21-module source review](v2-source-review.json).

The generic RUP core requires strictly earlier premises, validates unit propagation and conflict, and derives impossibility only for the supplied initial clause function. The wrapper's full conclusion additionally requires all ranges and a literal empty final clause. [Original source review](audit.json).

## Complete independent external replay

[Executed replay function](independent/replay.js) and [original result](independent/replay-result.json) validate all **19,836 additions and 1,183,030 hints** against the original 56,519-clause input. The last row is empty, at original ID 95,902 and dense index 76,354. The exact archive and both member hashes match. The Node CLI input loader is an unexecuted adapter; the preserved replay function itself reproduced the original in-memory result.

This external replay is distinct from the completed Lean probes. The longest probe uses 455 earlier derived premises, so it is a local implication conditional on its earlier rows. The [full-scan source review](full-scan-source-review.json) checks all 78 adjacent ranges, final empty-clause assembly, 91 required reports including the core, and uneven workload across groups. No full-scan job was launched by this reviewer.

## Exact uncompiled repair candidates

[Candidate status and full source hashes](candidates/v2/STATUS.json) and [reversible exact-text patches](repair-patches-v2.json) bind four source-reviewed candidates to owner commit `11d05b8c7337e60e56504abecbd3c007f1759811`:

- [CounterCap3SavedReview.lean](candidates/v2/CounterCap3SavedReview.lean): compare closed ordered lists by reflexivity, then apply the pinned list-to-array map identity.
- [CornerIncidenceReview.lean](candidates/v2/CornerIncidenceReview.lean): construct the missing nested list-product membership explicitly.
- [CornerSlotDecodeReview.lean](candidates/v2/CornerSlotDecodeReview.lean): check the 1,156 bounded coordinate tuples, then transport the original admissibility hypothesis.
- [CornerSavedBlockerReview.lean](candidates/v2/CornerSavedBlockerReview.lean): prove the symbolic literal-set relationship once, then check the 662 stronger ordered-list identities.

The theorem statements and original raw rows are preserved. The blocker refactor received a second independent review of its symbolic membership and image proofs. **None of these candidate bytes has been compiled.** The old receipts do not apply to them. Request and driver source hashes must be rebound before the owner's fresh compiler run; the required declaration and axiom gates remain intact.

The owner was sent the exact findings and candidate patches on PR #161. A fresh-head reconciliation caught the owner's first repairs before any competing repair branch or workflow was created.

## Remaining whole-proof obligations

The complete concrete Lean refutation, equality of the arithmetic decoder with `catalog.get`, and physical interpretation of every initial saved row remain necessary. The full all-board argument and original A214294 theorem are further obligations. This evidence PR is not an official target verdict, canonical acceptance, prize claim, or community approval vote.
