# Five accepted Green14 proofs missing from the submission batch

This packet recovers five unchanged, previously accepted Green14 subtarget proofs from `tharunekam/math-work` commit `cd80cae64f9f635199170ad51af25df6f5541015`. It supplies their original checker receipts, eight transitive prerequisite reductions and their receipts, source manifests, an integrity audit, and a prepared publisher description.

The archived batch contains 54 files: 19 reductions and 35 proofs, including one Erdős proof. Adding these five proof files would produce **59 files: 19 reductions and 40 proofs**. These are reductions and subtarget proofs; this packet does not claim five new mathematical discoveries, 59 fully solved problems, a fresh Lean check, or upstream acceptance.

The five original receipts explicitly classify their targets as `type: step` and `kind: known`. Those classifications are preserved in the manifest.

## What is preserved

- `proofs/`: the five exact Lean sources to add to the batch.
- `reductions/`: the eight exact transitive prerequisites needed by those five proofs. All eight already belong to the original 54-file batch. They are included for reproducibility and must not be counted as new additions.
- `receipts/`: all 13 unchanged accepted checker receipts. The source archive binds each receipt to its exact proof or reduction bytes.
- `source-records/`: unchanged Green14, followup, and recovered-batch manifests, plus the original 54-file PR description.
- `manifest.json`: exact targets, source and receipt hashes, prerequisite closure, previous fork heads, and explicit pending exclusions.
- `publisher-pr-body.md`: prepared 59-file batch description. It is a draft to use only after publisher preflight.
- `audit_integrity.py`: checks bytes, receipt identities and permitted axioms, source limits, target bindings, dependency closure, pending exclusions, and the 59-file description.
- `build_packet.py`: reproduces the recovered files and manifest from the pinned local archive commit. It refuses to overwrite different existing bytes.

The eight packaged reductions terminate at this existing canonical parent:

```text
reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean
```

That parent and its canonical imports are **not copied into this packet**. Resolve them from the upstream checkout and compare their exact inputs before relying on the saved receipts. The recovery's canonical comparison base is `f61845df6d132834e16fa9ddddf2cc0764345dbf`; all five additional proofs were checked at `a69229dda6eaaa37ef028e16a2efd9ac480a0446`. Their eight prerequisite receipts record their respective checker bases in the manifest.

The Green14 archive contains 58 accepted files and **17 files still pending kernel verification**. Those 17 sources are listed in `manifest.json` under `excluded_pending` and are absent from this packet and the proposed submission list.

## Integrity replay

Run from this packet directory with Python 3 and a local clone containing the pinned `math-work` archive commit:

```sh
python3 audit_integrity.py --source-repo /path/to/math-work
```

Without `--source-repo`, the script still verifies the packet's hashes, original source-manifest bindings, receipts, exact targets, scope, and dependency closure. With the option, it also compares every recovered source, receipt, and source record directly against the immutable Git objects. It does not invoke Lean or publish anything.

`integrity-audit.json` is the packaging run's byte-and-receipt audit, **not a new Lean verdict**. `SHA256SUMS` covers fixed packet files and excludes itself and that regenerable audit report. Original kernel verdicts remain byte-for-byte unchanged in `receipts/`.

## CLI publisher handoff

Use the current `math-work:main` `AGENTS.md` and `FLEET_SETUP.md`, and the single assigned publisher. Keep research, receipts, and coordination in `math-work`; copy only the allowlisted Lean submission files into the submission fork. Fork Actions remain disabled, and fork `main` stays aligned with canonical upstream.

### Existing batch identity

| Batch | Fork branch | Last manifest-recorded fork head |
| --- | --- | --- |
| Green14 and Erdős, 54 files before this supplement | `oma/batch-20261203-041200-c20e` | `64b3c88f46e6af63a889acca39c9fae36805fad6` |
| Separate recovered batch, 21 proofs | `oma/batch-20261202-231215-13p` | `b20ac3b8c337f53a464f53d3f47913d388bc8078` |

The 54-file batch records canonical merge base `f6ec3c6df0c893033ce2e71a42890c0e9ee359bd` and newer comparison commit `421ded135e962a37ac370e2ce7d822e235716ea9`. Its last recorded PR-creation attempt returned HTTP 502. These are preserved observations, not assertions about the current remote state. The separate 21-file batch is unchanged by this packet.

### Required publication sequence

1. Run the integrity audit and confirm `gh api user --jq .login` reports `tharunekam`.
2. Reconcile the current fork head and any upstream PR for the exact batch branch **before any retry or branch update**:

   ```sh
   oma_batch_branch=oma/batch-20261203-041200-c20e
   git ls-remote --heads https://github.com/tharunekam/open-math-agents.git \
     "refs/heads/$oma_batch_branch"
   gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
     -f state=all -f "head=tharunekam:$oma_batch_branch" \
     --jq '[.[] | {number, html_url, state, merged_at, head: .head.sha}]'
   ```

   If the head differs from the manifest, inspect and reconcile that state. Do not overwrite it or force-push. If a PR exists, continue that filing and preserve its queue position.
3. Use a shallow Git fetch or the documented GraphQL path to read current upstream. Check canonical paths and `https://lefttosolve.com/api/pending?view=earliest&paths=...&by=tharunekam` for the exact proposed targets. Do not run REST contents/commits/trees loops. Do not duplicate a solution already present or an earlier pending submission.
4. Prepare a clean `[batch]` based on current upstream, using the original 54-file allowlist plus `manifest.json`'s five `additional_files`. Preserve the existing branch history where applicable. Compare the exact registered parent, prerequisite reductions, checker policy, and pinned dependencies. If those inputs changed materially, run the unmodified official linter/checker for the affected candidate and preserve a new separately identified receipt. The saved accepted verdicts do not certify changed inputs.
5. Confirm the full submission diff contains only the intended Lean files, each at most 524,288 bytes. The proposed manifest has 59 unique paths; the eight packaged prerequisite reductions are already among the original 54. Use the current `tools/oma.sh` batch workflow. Push only a reconciled, nonconflicting submission branch, and read its exact head back.
6. Repeat the exact upstream PR lookup after an ambiguous response. Use an existing PR when one is found. Create a new `[batch]` PR only after a successful empty lookup and current target preflight, with the actual head and validation evidence added to `publisher-pr-body.md`.
7. Record the returned canonical PR, actual head, per-file hosted verdicts, and eventual merge in the worker checkpoint. A successful fork push or accepted local receipt is not a canonical merge.

The publisher must not include the 17 kernel-pending sources. No public submission or remote mutation was performed while constructing this packet.
