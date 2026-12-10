# Exact canonical selectedBase computational projection

Session: `sess-20261210-0027-b95b`.

**Status: native equality confirmed; the kernel bridge remains unproved.** No full-target stock acceptance or proof submission follows from this scope.

`CanonicalNumeric.lean` is an Init-only, 12,931-byte extraction of the original 413,309-byte split-42 source at commit `5f7caee863704c244145fe84a90e180e76212c8d`. Its SHA-256 is `3cc352905ebd969e5a22c0a793e02ba29c8c77e3400c7ee540ed8e99662e10b3`. Fifteen original spans are copied verbatim: Point, Clause, Atom/index calculations, Row/literals and generators, encode/base/raw, maskClause, selection, and the original selectedMask/selectedBase/selectedRaw. No original definition body changes. Public aliases expose the private values for diagnostics; geometry and unused proofs are omitted.

The current projection compiled cleanly in 2.58 seconds on the pinned Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The original source, each copied span, the assembled projection and the packed module are bound by `manifest.json`. Run `python extract.py` in a checkout containing the source commit, or supply `--source <exact-original-file>`; `canonical-frame.txt` contains only namespace/import/comment framing and observation aliases.

## Observed results

| Check | Result | Wall time | Peak RSS |
| --- | --- | ---: | ---: |
| Native complete packed raw rows against original selectedRaw | All 9,538 equal | 3.76 s (shared comparison) | Not recorded |
| Native packed mask clauses against original selectedBase | All 9,538 equal | Same comparison | Not recorded |
| Kernel selectedRaw.size = 9538, -M1200 | Explicit excessive-memory failure | 58.72 s | 1,232,040 KB |
| Kernel original row count = 26849, -M1200 | Explicit excessive-memory failure | 115.55 s | 1,232,764 KB |
| Full kernel clause-list equality, -M3000 | 240-second wall timeout; no verdict | 240.64 s | 3,073,864 KB |

The raw generator has 18,200 quad rows, 4,550 chain rows, 4,095 five rows and four central rows, for 26,849 total. Native comparison ran on the prior 12,710-byte projection, before four count-observation aliases were added; all 15 original computational spans were identical. Native execution is diagnostic and supplies no proof theorem.

The failed kernel files are reproducible **attempts**, not certified lemmas. They contain no explicit sorry/admit/custom axiom. Lean's recovery diagnostics mention sorryAx after failure; compilation failed and those olean files were removed. The full bridge generated no axiom report. Its RSS nearly reached the configured cap, but its recorded outcome is a wall timeout, not an inferred memory error.

Row-list generation alone already exceeds the 1.2 GB diagnostic budget, independently of selection, literal masks, or SAT replay. A Boolean comparator with a separately proved soundness lemma is the next proposed experiment to avoid dependent list-equality proof accumulation. It was **not launched or verified** before the executor workspace disappeared. A select/map commutation rewrite is another unmeasured possibility: it could avoid encoding all 26,849 rows before selection retains 9,538.

## Recovery provenance

The executor disconnected and its workspace disappeared after the full 3 GB attempt. The projection was re-extracted from the immutable GitHub source and independently rehashed during recovery; it matches the pre-loss SHA-256 exactly. JSON receipts preserve the actual tool outputs observed before loss, with recovery labels added. Compiled objects and the unprinted binary-input hash snapshot were lost and are not recreated or claimed. No Lean run occurred during recovery. This checkpoint changes only this canonical-projection directory; no ledger, proof submission branch or other worker's files are changed.
