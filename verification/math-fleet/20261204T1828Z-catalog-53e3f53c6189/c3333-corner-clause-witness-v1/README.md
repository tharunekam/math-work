# Clause-derived incidence witnesses — separate candidate

This candidate replaces the external prefix witness trie with a small deterministic function of the actual saved clause. It is separate from the running fast-cover pilot and has not been compiled by Lean.

## Lean interface

`CornerClauseWitnessReview.lean` imports only `CornerFastIncidenceReview` and exposes one theorem:

`clauseCheck_sound packing saved accepted b same`

Here `accepted` is the Boolean equation `clauseCheck saved = true`, and `same` says that `b` agrees with the physical packing valuation at IDs below 1442. The theorem directly applies the existing `fastCheck_sound`. It adds no input-CNF satisfaction assumption and remains suitable for the counter-extended physical valuation.

The derivation selects a candidate word:

| Saved clause form | Candidate |
| --- | --- |
| Two negative tile literals | Their tile indices form a conflict primitive. |
| A negative tile literal followed by a negative hole literal | Their tile and hole indices form a tile-hole primitive. |
| A final positive hole literal | That hole position determines a cover primitive. |
| Anything outside these shapes or numeric ranges | Invalid tag 3. |

Selection is not acceptance. The unchanged fast checker still verifies the decoded bounds, physical primitive validity, and inclusion of every signed primitive literal in the saved clause. The complete five-cell footprints are retained.

## Executed replay

The Python mirror read the exact hash-pinned archive and CNF, then checked all 53,840 original prefix rows. For every row it verified the candidate word's low fields against the pinned prior generator, all bounds, primitive validity, signed-literal inclusion, and exact ordered-clause equality.

The checks passed for 289 covers, 48,431 tile conflicts and 5,120 tile-hole clauses. The original 45,614 interior and 2,817 exterior conflict occurrences are preserved. All 1,044 distinct pairs whose overlap lies entirely outside the northwest region remain represented by 1,400 saved row occurrences. No prefix row reached the invalid fallback.

The replay also checked the direct arithmetic decoder against all 1,152 slots in the original catalog order. The policy preflight found exactly one theorem, the intended single import, one axiom-report command, and no prohibited source tokens.

The receipt records Python execution and static source policy only. It is not a Lean proof, a full kernel scan, an official verdict, or publication readiness.

## Reproduce preparation checks

From this candidate folder, run:

```bash
python3 -B replay.py --archive /path/to/c3333-catalog-review.tar.gz
```

The archive SHA256 must be `aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612`. The reference generator and source-policy driver are pinned and included solely to reproduce the preparation receipt. No external Lean witness trie is generated, imported, or required.

The fast adapter must pass its current hosted pilot before this separate candidate is queued. No full kernel scan or workflow is included here.
