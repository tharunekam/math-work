# Bounded fallback case 10 diagnostics

All three tests use source-bound numerical projections from the submitted candidate and pinned Lean 4.33.1. Each projection preserves the original 990 words, units, choices and selected mask. The generated modules compiled to nonempty objects, whose hashes appear in each receipt. None of the case-10 theorem attempts passed; no failed object is accepted or published as a proof.

| Variant | Full candidate SHA256 | Case check seconds at -M1800 | Outcome |
|---|---|---:|---|
| Submitted fast arithmetic source | 19b2e597fd1218a13de26c5414e6a6bebcc30d0552c229e07403411889816335 | 9.194 | Failed |
| 128-row chunks for packed data | 994ee57e72ef29f072f6900e9806739f2ac241357613a581d4094a94893ef18b | 9.503 | Failed |
| Initial clause read through existing trie | 079e2b5b0b1817e83041fa31c9d03072743330cb9bcdc5a0c3b7ec6525908408 | 9.267 | Failed |

The chunked and trie-read attempts reported cumulative child peak RSS of 1,845,880 KiB and 1,843,972 KiB respectively. The submitted-source runner did not measure peak RSS. All failures use Lean's generic `Decidable` did-not-reduce message; that message alone does not distinguish a kernel resource exception from an opaque computation. The observed peaks are consistent with the configured memory limit. They do not show that the mathematical case is false.

The packed-data variant contains 75 blocks of at most 4,864 bits; all 9,538 row words round-trip exactly. Its reduced shifted-bit-volume estimate did not establish a runtime improvement. The initial-read variant changes only one untrusted reconstructor read, using the trie that already holds the same original clauses. Neither isolated change resolved this bounded failure. Both deterministic variant generators are kept beside their receipts; the running hosted source remains unchanged.

The local source has no `sorry` or `admit`. The printed `sorryAx` in an error log is compiler recovery after the failed tactic, not an accepted theorem. The full registered H2 remains UNVERIFIED. Hosted run 48450664428, event faac925786c21ad2c677c98ba980833204c4a055, is the separate official acceptance gate.
