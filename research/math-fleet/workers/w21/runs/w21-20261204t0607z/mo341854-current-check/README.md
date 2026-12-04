# W21: current official check of existing MO341854 proof

This isolated Phase 1 packet checks the unchanged proof in upstream PR177886.
It is not a new mathematical claim or a merge receipt. The original proof owner
retains ownership. Root owns coordination task
`w21-merge-reconciliation-and-pr177886-metadata-20261204`, generation 1.

## Immutable bindings

- Existing PR: https://github.com/lefttosolve2/open-math-agents/pull/177886
- Submitted proof head: `67a0d8a2ad041598284671e9e815b16821185c24`.
- Candidate: `proofs/mo-341854.lean`, 41359 bytes,
  SHA-256 `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c`.
- Canonical checker launch pin: `93e15ed7d4ecd8dba1e2b07622e4ed98346e7969`, observed by root at prelaunch.
- Direct-source baseline for the statement and eleven expected policy blobs:
  `8126da9271f0e6aa5089621a7f04cd63d39fe755`.
- Exact theorem: `OMA.solution : type_of% @OMA.S_mo_341854.main`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Lean: `leanprover/lean4:v4.33.1`; Mathlib:
  `0df444a360eaa60ab8c11dca51a86af692955474`.

The proof and canonical statement were fetched by immutable commit and their
UTF-8 bytes independently hashed. All eleven trusted checker and policy Git
blobs were directly verified at the baseline commit above. Their equality at
the newer launch commit has not yet been observed: the runner must establish
that equality using the unchanged fail-closed blob and source guards. The
statement and canonical-proof absence observations also belong to the baseline.
The driver is byte-identical to the
successful archived MO387302 original-checker driver. The installer is copied
into this packet and verified against its previously known SHA-256. The pinned
Formal Conjectures toolchain and dependency manifest were read directly.

## Execution and acceptance

The workflow runs only on pushes to `research/math-fleet/w21` that change its
own workflow file or this packet. It has read-only repository permissions,
uses immutable action pins, and disables persisted checkout credentials.
It runs entirely in math-work Actions; it does not enable or change fork Actions.

The runner first verifies its exact evidence/checker/runtime commits, canonical
source inventory, source hashes, unique statement module, all eleven trusted
policy blobs, and installed dependency revisions. It executes the unchanged
official command:

```sh
bash tools/check.sh proofs/mo-341854.lean /absolute/results/verdict.json
```

Only exit status zero, the original accepted verdict for this exact target, and
the original nonce-bound final axiom report within
`propext, Classical.choice, Quot.sound` produce `official_checked: true`.
Checker, candidate, statement, and runtime identities must remain unchanged
afterward. Runtime's tracked `lakefile.toml` modification performed by the
official checker is captured separately.

The artifact preserves complete stdout and stderr of every invoked command,
exact command/working-directory/exit/timing records, the original verdict,
final audited axioms, compiler identity, source copies, before/after hashes,
bootstrap logs, provenance, and SHA-256 checksums. The unmodified official
checker itself bounds the diagnostic log embedded in its verdict; this packet
does not alter that behavior or claim the embedded log is unbounded.
The artifact's `result.json` always keeps `upstream_merged: false`.

Source preparation and syntax/hash checks are not Lean verification. A fresh
accepted Actions result is still required. Root completed its prelaunch checks:
the PR remains open at the recorded head, the generation-1 lease remains owned
(ops revision 290), and the latest 100 math-work runs contain no matching
MO341854/w21 run. Root then selected the newer launch pin above. A later canonical main commit
does not silently change this request; its immutable pin remains reviewable.

## Local preparation

The source-preflight record records the immutable reads and deferred runner
checks. `verify.py` is the original generic driver; no official checker or
proof source was modified. Root commits only the workflow and this packet.
