# Independent publication-packet review: MO485909

**Verdict: pass for the static publication packet. Fresh official checks remain pending at this review.**

Reviewer: `/root/coordination_live`, independent of packet author `/root/publication_audit`. Parent run: `w06-20261203T2204Z-publication-resume`, worker generation14, target generation2. Reviewed at 2026-12-03T22:11:06.474634+00:00.

## Exact objects and source fidelity

The raw statement commit hashes to `a55c1f538e11fb2bc6715b4f2e68fd67f8710dea` and has exactly one parent, `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. The raw proof commit hashes to `9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5` and has exactly one parent, the statement commit. Their tree IDs equal the manifest. Each commit adds exactly its one intended Lean file; the combined diff adds only `statements/mo-485909.lean` and `proofs/mo-485909.lean`.

Both source files match their old checked sources byte for byte. The statement SHA-256 is `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd`; the proof SHA-256 is `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb`. Their Git blobs are `6a1dd91073b2283314e2af90100d19b0dc8d211b` and `5b948d8ddf8a38727aea60f584aaf8f4027e76fb`. No tools or catalog files differ from the base.

The bundle SHA-256 is `0b2b898a6d2fe6bcb6652cf5b55b148e131cad2c615c4e829f18e1dda449eca8`. `git bundle verify` exited0. The bundle advertises the exact proof head at `refs/heads/mo-485909-publication`, requires the recorded base, and its eight-object pack has a valid SHA-1 trailer. Independent in-memory decompression confirmed both exact commit objects and both exact Lean blobs are physically present. The receiving repository must have the base commit and its reachable tree objects; map the exported ref explicitly to the intended canonical publication branch.

## Runner and workflow

The runner pins base `37eb90517bc40d91aab4112d53f71fa90b2eed4e` and tools tree `7e418afaec07b4eb3fbd133b402268d22bed642c`. The checker and linter bytes at that base match the declared SHA-256 pins. It reconstructs each ordinary Git commit, asserts its complete parent list, tree and one-file diff, then calls the unmodified official linter and checker at the exact statement and proof heads. Official statement and axiom guards remain in the checker. `OMA_CHECK_GIT_SOURCE=1` is its existing sparse-source loading option, not a checker bypass.

The revised runner changes the base/tools pins and removes a premature Mathlib checkout assertion before hydration. The required exact Mathlib revision assertion remains after hydration; Lean4.33.1 and formal-conjectures pins also remain. `bash -n` passed. The proposed workflow equals the root workflow; compared with committed HEAD, only `SOURCE_DIR` changes to this new run directory. Its isolated runtime, exclusive lock, action pins, permissions and artifact preservation remain unchanged.

## PR description

The draft consistently presents a complete negative answer at p=2, expressly limits the formalized claim to p=2, and describes the accompanying concrete analytic-model certificate without claiming to instantiate a general bundled noncommutative Lp library. It identifies the standard normality and finite-energy interpretation boundaries. It credits the individual-row reinterpretation of Defant and Junge Example6.5 and makes no first-discovery or cash-prize claim. This matches [the prior independent source/model review](https://github.com/tharunekam/math-work/issues/39), reused because the Lean bytes are identical.

## Release conditions

No static defect was found. This review did not execute Lean or the official checker and is not a fresh acceptance receipt. Observe accepted official verdicts for both exact heads before filing, link those receipts in the prepared PR verification section, and perform the normal fresh ownership, filing-order, fork-head and existing-PR reconciliation. The proposed PR text describes the intended pre-filing check; it must not be used to imply execution before receipts exist.

Only `publication-review.json` and `publication-review.md` were written by this reviewer. No remote state, submission branch, source, checker, workflow, timer or credential was changed.
