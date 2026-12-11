# Future original stock-checker gate

This route is prepared for the complete registered H3 file, after all finite
premises are proved and assembled. It has not been run for a new ced9 submission.
Pure cell receipts are not a stock acceptance verdict.

## Exact authenticated inputs already available

Read the existing setup and authentication code at immutable math-work commit
`4baee40c9254acf3be2b2acad5fee36bd3fe203f`:

```
verification/erdos1052/session-e6b4/h3/split-48455811204/
```

`setup/reassemble.py` reconstructs the 17-part original setup archive.
`setup-audit.py` authenticates the archive, all payload members, canonical source
blobs, compiler/dependency revisions, genuine native traces, and original command
evidence. Its `audit(...)` result must equal the committed `setup/receipt.json`.

The original archive is 16,890,377 bytes, SHA-256
`7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0`.
It came from run `48455811204`, head
`31cb3dfba82049870d3888f0f481a53fa7cedf49`, artifact `16360316827`.
The source snapshots also authenticate all nine ancestors ending in
`OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1`.

`stock-source-audit.json` compares the seven original checker/catalog files and
nine canonical reduction files with the Git tree of upstream
`0e68ae68658537abd03319e41e496b4639f23fda`. All **16** exact Git blobs match the
authenticated archive. This was a source-identity read, not a compilation.
Repeat the comparison against the fresh upstream base used for submission.

The original working restoration pattern is in
`.github/workflows/erdos1052-h3-e6b4-bridge.yml` and its `bridge/check.py`, at the
same pinned input revision. The completed prefix run was independently
authenticated later under `verification/erdos1052/session-da78/h3-prefix/`.

## Hosted sequence for the final candidate

1. Pin a fresh canonical `lefttosolve2/open-math-agents:main` commit. Check out its
   original `tools`, `data`, and exact nine reduction paths. Avoid unrestricted
   source-tree materialization and avoid `git ls-tree -l`, which can force lazy
   blob downloads. A plain `git ls-tree` provides the required blob identities.
2. Check out the candidate's immutable source commit in a separate research
   directory. Authenticate its complete byte count and SHA-256 before copying
   it to the official target:

   ```
   proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean
   ```

   The single-file lint limit remains 524,288 bytes. The historical monolith was
   already 497,371 bytes, so assembly must verify its actual final size before
   spending a stock run. The final theorem must remain the exact registered H3.
3. Install the genuine Lean 4.33.1 release with the archive checksum used by the
   pure harness. Clone Formal Conjectures at
   `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Restore its ordinary Mathlib cache
   and verify every package revision against `setup-audit.py`'s `pins` map.
4. Reassemble and authenticate the archived setup using the unchanged original
   auditor. Restore only its authenticated nine ancestor source/native facets
   and its exact Lake configuration, following `bridge/check.py`'s restricted
   82-file extraction. Do not copy the old unaccepted candidate over the new one.
   The currently pinned canonical ancestor source blobs must equal the archived
   blobs before these native objects are reused.
5. Warm the actual ancestor import closure with `lake build` and verify that
   `FormalConjectures/ErdosProblems/1052.olean` exists. Require the subsequent
   `lake --no-build --no-cache build <final-ancestor-module>` check to succeed.
   Preserve all warm-up logs and the hashes of actual native imports.
6. Run **the unchanged current official linter and checker** from the fresh
   canonical checkout. Do not replace the stock guard, axiom auditor, or limits:

   ```bash
   python3 -I tools/lint.py "$candidate_path" data/catalog.json > result/lint.json
   OMA_FC="$formal_checkout" OMA_CHECK_GIT_SOURCE=1 \
     tools/check.sh "$candidate_path" "$absolute_verdict_path" \
       > result/check.stdout 2> result/check.stderr
   ```

   Capture the exact environment, command, Lean version, canonical base commit,
   candidate source hash, raw exit code, complete streams, and raw verdict. The
   unchanged stock limits are 60 seconds for staging, 1,200 seconds for the
   imported module build, and 1,800 seconds for candidate compilation. The
   hosted job needs enough total time to preserve evidence after those limits.
7. Acceptance requires exit zero and the actual original checker JSON saying
   `"verdict": "accepted"`, with the exact theorem guard and only the standard
   three axioms. Independently review those same candidate bytes. Then follow
   the separate publication claim, duplicate-filing audit, fresh submission
   branch, and clean upstream PR procedure.

The existing bridge diagnostic deliberately omits the final `OMA.solution` and
both large Boolean computations. Its acceptance cannot replace step 6. The
archived setup is useful because it authenticates expensive unchanged ancestors;
it makes no claim about the new candidate or its final computational leaves.

## Read-only route audit

The preparation agent fetched no full Mathlib cache after the local volume
pressure was detected. It did not alter the official checker, activate a stock
workflow, create a submission branch, or publish a proof. The source comparison
is preserved solely to make the future final gate concrete and reviewable.
