# Selection and provenance

The 3 December 2026, 01:59 UTC mathematical snapshot supplied the written arguments, reviews and finite evidence. Each entry identified as a snapshot copy in [the manifest](MANIFEST.json) was compared byte for byte by SHA-256 and byte count with the original file record. Its section-specific checksum lists are also preserved. The directory name `research-resume` is retained for relative paths used by manuscript commands. It contains only the selected research materials.

## What was retained

| Subject | Material and dependencies |
| --- | --- |
| Coordinate replacements in cubes | Graph masks, pair certificates and duals, direct verification programs, square counts, symmetry cases and the lower-dimensional finite searches. The original case split, encoder, final per-orbit solver outcomes, and the separate C++ enumeration and reconciliation remain together. |
| Single-star constructions and asymptotics | Small counterexamples, periodic and coordinate-block searches with stated domains, half-density constructions, finite core and matching checks, written moment bounds and separate reviews. Small finite witnesses have their own verification paths. |
| Fully frustrated cube signings | Hall replacement arguments, restricted stability results, the first-failure reductions, their mathematical review, and the subsequent literature correction. |
| Odd hyperperfect numbers | Divisor-sum reductions, three-prime defect and exponent arguments, exponent-five and exponent-nine case analyses, fixed- and variable-gap arguments, separate algebraic reviews and finite verification programs. The bounded searches attached to these notes retain their stated parameter domains. |

Within the mathematical directories, superseded preliminary solver runs and exploratory searches were omitted. These were the five standalone `smt_n*.log` probes in `erdos86-star-challenge` and seven preliminary outputs in `erdos86-pair-challenge` (`glue_sample.log`, `q4_greedy.log`, `q5_odd.log`, `q6_gauge.log`, `q6_odd.log`, `q7_twins1.log` and `q7_twins2.log`). The completed orbit logs and the independent exhaustive certificate remain. The retained glue seed data, full-orbit results and optimizer logs support numerical statements in the manuscripts. The optimizer counts describe the runs performed. They carry no exhaustiveness claim. Two additional standalone sources have descriptive paths in this edition, `erdos86-audit/verify_q6_parity_lift.py` and `mccranie-audit/three-prime-search.cpp`. Their bytes are unchanged. Papers and reviews record their own proof scopes independently of the latter search.

This edition omits project administration, earlier editions, exploratory candidate lists and unreviewed draft material. It preserves the archived author's words for the selected mathematical manuscripts, including statements of what the author knew at the time. The latest reviews qualify earlier status and priority statements where indicated in the README.

## Sources outside the 01:59 snapshot

All six paths below are under `research-resume/`. The manifest records the original byte count and SHA-256 for each source.

| File | Origin and scope |
| --- | --- |
| `mccranie-next/DefectCore.lean` | Exact local source for the nine helpers in the historical Lean verification record. The new explanatory note retains the historical axiom information and the limits of the run. |
| `mccranie-euler-five/necessary-conditions.md` | Existing local manuscript supplying the Euler-prime congruence used in `pair-gaps.md`. Its inclusion restores the citation. The congruence was reviewed. Inclusion gives no blanket independent sign-off on every additional observation in this source. |
| `mccranie-euler-exponent/exponent-nine-patterns.md` | Existing local analysis cited by `middle-four-two-remainder.md`. It states necessary profile conditions for an unbounded family. Feasible profiles do not furnish solutions of McCranie’s equation. |
| `mccranie-euler-exponent/exponent_patterns.py` | Existing exact rational feasibility checker referenced by the exponent-nine pattern manuscript. No additional execution or independent review of this checker was performed in preparing this edition. |
| `erdos86-global-replacement/prior-art-audit.md` | Subsequent source comparison, including the stronger checkerboard distance bound from the published spectral estimate. It distinguishes deductions from checked papers, references obtained indirectly and unsettled priority questions. |
| `erdos86-global-replacement/root-review.txt` | Expanded local copy of the mathematical review. The historical text is preserved in full, followed by the subsequent review of the checkerboard comparison. |

The README, this selection note, the public Lean verification note and the manifest were prepared for this edition. The package-integrity checks covered paths, file lengths, digests and archived bytes. Finite mathematics and historical compilation results were not rerun during assembly. The manifest enumerates every other file. A manifest cannot contain its own final digest, so the digest of the complete ZIP is reported separately.
