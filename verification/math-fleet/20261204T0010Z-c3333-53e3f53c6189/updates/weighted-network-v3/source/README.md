# Weighted network V3 — one local row-reconstruction proof repair

**This is an uncompiled full-module candidate.** It changes only the body of
`Packing35.WeightedNetworkReview.cross_formula_eq`. All eleven statements and
axiom-report names, every public definition, all 66 gates, all 903 ordered
literal clauses, the other ten proof bodies, imports, comments and source
options remain byte-identical to the frozen V2 source.

The source is `WeightedNetwork35Review.lean`, 85,098 bytes, SHA-256
`2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9`.
Its exact V2 basis is 84,239 bytes, SHA-256
`cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730`.

## Actual evidence motivating the candidate

The full V2 run **47278861761** failed with an OOM kill after approximately
214.572 seconds. It produced no compiler error entries or stdout/stderr. Its
five dependencies passed 54 reports, but the weighted module did not pass.

The subsequent exact-prefix run **47282660429**, commit
`197ebe635f698d036ed585f5a290cb0df6af26c0`, produced the following actual results:

| Prefix | Last included theorem | Result | Elapsed | Reports |
|---|---|---|---:|---:|
| A | `cross_level_0_conservation` | Kernel compile succeeded | 19.216 s | 1 |
| B | `cross_gates_conservation` | Kernel compile succeeded | 23.819 s | 7 |
| C | `cross_formula_eq` | `module_timeout`, exit −15 | 180.819 s | 0 |

The successful-module audit contains exactly **62 reports**: 54 dependency
reports plus A's one and B's seven. C's stdout/stderr and compiler-error list
were empty. Its cgroup `max` counter rose to 5214; `oom` and `oom_kill` remained
zero. This was a timeout, distinct from the earlier full-module OOM kill.

The exact raw prefix receipt is 28,775 bytes, SHA-256
`8919536693dea356ef3fa91813c0ff5f707b0515dbc7ba4f5bf88e67f1ebc858`.
Its independently verified artifact-integrity report is 12,688 bytes, SHA-256
`d73549115aca2cd72183faf7b7134c8368671d033c17e69f9b6338406d288b8f`.
Integrity passed; the complete diagnostic request remained unsuccessful.

These results establish the six level proofs and telescope in the successful
namespace-separated B copy. They narrow the remaining investigation to the
new C block: unit/clause definitions and the formula equality. They **do not
identify an individual internal command** as the location of the timeout.
The prefix results provide no replacement credit for the full weighted module.

## Exact proof delta

The old proof asked `decide +kernel` to compare the complete literal clause list
with the list extracted from a recursively assembled array formula. The new
proof uses two local facts inside the same theorem:

1. Converting a CNF append to a list yields the append of its two row lists.
   This is the existing `Array.toList_append` theorem applied to the CNF fields.
2. Converting `assemble gates` to a list yields a `List.foldr` concatenation of
   the individual gates' row lists. A structural list induction proves this
   fact using the first local fact.

The concrete equality is rewritten through those facts before the 66 gates are
unfolded. The existing `Array.toList_map` theorem converts the primitive signed
substitution maps to list maps. Ordinary reflexivity then checks the exact
ordered rows. The original `Array.toList_inj` and CNF reconstruction finish the
same theorem statement.

This construction uses list concatenation of each gate's small seven- or
fourteen-row schema instead of asking the kernel decision procedure to compute
the complete nested array assembly. It introduces **no public helper**, axiom,
native decision, alternative gate table, row deduplication, or extra hypothesis.
The intended resource benefit remains **unmeasured** until actual hosted
compilation. The source inspection motivates this candidate; the diagnostic
timeout alone does not prove which expression consumed the resources.

`PROOF_BODY.txt` contains the complete 1,102-byte replacement. `source.diff`
shows the sole body change from the old 243-byte proof. Every byte outside that
body is preserved, including the exact literal 903-row definition.

The separate focused independent review is
`WEIGHTED-NETWORK-V3-SOURCE-REVIEW.json`, 8,079 bytes, SHA-256
`e2ba9d7040e837b37f8ff2a955c335bc80e475bc35cb0921a8a56a5e59a5d15c`.
It verified the exact one-body delta and cached interfaces, found no concrete
mathematical/API/tactic-shape blocker, and required no source change. It did not
inspect an actual elaborated residual simplifier goal or claim any runtime
improvement. The reviewed source bytes remain unchanged.

## Acceptance and limits

The next full-module check must still require **six modules / 65 reports**,
including all **eleven weighted theorem reports** and the exact five accepted
signed dependencies. The requested resource bounds remain **300 seconds** for
the weighted module, **1,320 seconds** for compilation, **180 seconds** for
audit, and **6g** memory. This packet changes no runtime driver or source limit.

The mathematical scope remains the first cross counter: 69 boundary input
occurrences, 66 gates across six levels, 896 gate clauses and seven target-three
units. It does not add auxiliary extension, physical boundary semantics, the
other 20 counter networks, a complete CNF refutation or the full target result.

## Reproducible preparation check

Run `python -B prepare_v3.py`. Its entry point is check-only. It reconstructs
the candidate in memory from the frozen V2 source and the exact replacement
body; checks the diff, every statement/report and data-preservation claim;
binds the actual successful and failed receipts, artifact integrity and cached
interfaces; and verifies all original acceptance and resource requirements.
A guard rejects file mutations, subprocesses and network calls. Once sealed,
the check also verifies the complete manifest.

All dependencies remain in their existing folders. No historical directory or
ZIP is copied into this small preparation packet. Static checks and source
review do not establish Lean acceptance, allowed axioms or improved runtime.
