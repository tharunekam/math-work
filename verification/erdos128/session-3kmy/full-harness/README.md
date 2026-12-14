# Fin10 closed donor and selected support: separate hosted gate

This is the isolated continuation of `sess-20261214-0602-3kmy`'s geometry gate. It does not alter that gate, claim a registered stock checker verdict, or remove the sixteen-vertex endpoint's selected-support hypothesis.

The frozen full request covers 2,248 distinct modules:

| Component | Modules | Current gate |
| --- | ---: | --- |
| Exact original common basis | 8 | Historical source/object/log authentication; fresh independent kernels on each runner |
| Original numerical objects | 1,890 | Historical source/object authentication; one assigned current independent kernel per object |
| Deferred numerical sources | 247 | Fresh synchronous warnings-as-errors compilation and a separate kernel process |
| Repaired geometry | 49 | Fresh strict compilation and a separate kernel process |
| Independent geometry literal contract | 1 | Fresh strict compilation and a separate kernel process |
| Original exceptional-cell closure, ending in `FifteenAssembly` | 3 | Fresh strict compilation and a separate kernel process |
| Original aggregate, ending in `OriginalTenClass` | 44 | Fresh strict compilation and a separate kernel process |
| Support sources, wrappers and literal contracts | 6 | Fresh strict compilation and a separate kernel process |

The final process also freshly imports the entire closure and prints the axioms of all twenty-four named endpoint/literal declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The closed original ten-class donor is unconditional apart from its stated weight and independent-set premises. The sixteen-vertex lift retains the original `Fin 59` selected-support premise. Neither result establishes the registered heavy-core hypothesis or the Erdős 128 root theorem.

## Work distribution and provenance

`assignments.json` assigns all 1,890 numerical objects exactly once, in sixteen nearly equal groups. The 247 deferred sources form thirty undirected import-connected components. Every component stays within one worker; whole components are distributed greedily by authenticated source byte count. Each worker preserves the original topological order. The largest components contain 49, 46, 35 and 29 modules. Their runtime is not inferred from byte count.

Each worker authenticates the fixed historical source archive and complete original object basis. It first checks the eight common objects, compiles its deferred group, then checks its numerical assignment. Deferred compilation runs first to reveal new elaboration or strict-linter failures early. A successful receipt still requires every assigned check. No geometry success is a prerequisite of these workers.

The old eight common sources and objects remain byte-identical. Their six observed historical lint warnings remain recorded; their historical plain compilation is not described as strict. The 939 direct numerical objects have authenticated old source/command/output/object records. The 951 older split objects have authenticated exact source/object bytes and nineteen inherited root provenance records; their older raw compile logs are **not reauthenticated here**. Every one of those 1,890 numerical objects therefore receives a new independent `leanchecker` process. Historical statuses remain pending-current-kernel observations in the importer records; current kernel receipts supply the new acceptance evidence.

The numerical reader is a copy of `history/reuse_ordinary.py` with only its helper import directory changed. `reuse_common.py`, `common.py`, `prepare.py`, and `pins.json` are byte-identical to the reviewed geometry copies. `split-19.json.gz` is copied byte-for-byte from the authenticated historical packet. All executable controls, this split record, and the worker assignments are bound in the request to one immutable source commit.

## Joining workers

The final job requires all sixteen successful worker jobs in the current run and attempt. It fetches exact artifact IDs and original ZIP digests from GitHub's authenticated API, verifies those ZIPs, and then verifies exact archive members, raw command byte streams, source/object hashes and receipts. It rejects a mismatch in the source commit/tree, raw request bytes, event commit, run/attempt, compiler/checker/Lake bytes, all nine package revisions, Mathlib root object, or full unchanged common/numerical source-object basis.

The final runner authenticates the historical objects again. Worker uploads contain only newly compiled deferred objects; they do not duplicate the 1,890 archived numerical objects. No deferred object enters the final import path until every worker receipt is accepted. The final runner then strictly compiles fifty geometry/contract modules, three exceptional-cell modules, forty-four aggregate modules, and six Support modules. Every compile is followed by a new kernel process. The complete reused basis and all newly compiled objects are rehashed at completion.

Receipts and new objects are uploaded separately. Each worker's receipt contains exact commands and raw stdout/stderr, current runtime metadata, frozen request, and historical authentication records. Large already-pinned historical ZIPs are referenced by their immutable IDs/digests rather than duplicated. The final receipt includes a compact verified worker index and bindings to the original same-run worker receipts; those artifacts preserve each worker's full raw evidence. `summary.json` supplies a small reviewable outcome. Failure receipts are uploaded too.

## Runtime and command bounds

The hosted runtime is the original Lean 4.33.1 release, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The runtime preparer binds the official release archive and all nine package revisions. It obtains the genuine full Mathlib cache because the unchanged sources import `Mathlib` broadly. It does not reuse application proof objects from an unbound cache.

Each new compile runs:

```text
lean -j1 -DElab.async=false -DwarningAsError=true -o Module.olean Module.lean
leanchecker --verbose Module
```

The default per-command timeout is 1,800 seconds. Matrix jobs have a five-hour bound; the final job has a four-hour bound. All commands record their actual duration. Current common/geometry kernel observations were approximately 3.3 seconds per small module; this is an estimate for planning, not evidence of numerical acceptance or a guaranteed duration. Numerical assignments contain 118 or 119 checks. Source-byte balancing does not guarantee equal compile costs. Original plain numerical compile timing is recorded separately in `history/historical-job-timings.json` and is not a current kernel timing claim.

The workflow has `contents: read` and `actions: read` only. GitHub tokens are supplied only for artifact API reads, excluded from Lean/checker environments, and not forwarded to signed artifact-storage redirects. Commands do not write GitHub state. Hosted bootstrap is explicitly refused outside GitHub Actions.

## Freeze and activation

The parent session commits all reviewed sources, updated geometry and Support reviews, historical inputs, and this complete inert harness first. Then:

```sh
python3 -I verification/erdos128/session-3kmy/full-harness/freeze.py \
  --repository . \
  --source-commit FULL_IMMUTABLE_COMMIT \
  --output verification/erdos128/session-3kmy/full-harness/requests/full.json \
  --active-output verification/erdos128/session-3kmy/full-harness/active.draft.json
```

The freezer checks committed source bytes against the current geometry and independent Support reviews. It emits only an inert draft selector. The parent copies that reviewed selector to `active.json` and `prepared-workflow.yml` to `.github/workflows/erdos128-fin10-full-session-3kmy.yml`, then pushes with the session's normal rebase/ownership discipline. Only those two trigger paths start this separate workflow.

If a fresh deferred or aggregate source needs a statement-preserving repair, put the replacement in the owned `Deferred/` or `Aggregate/` directory and supply a committed byte-bound JSON list through `--overrides`. Replacements of common or reused numerical modules are forbidden. Every override and its dependencies must still fit the checked worker topology, or the request is rejected. The frozen original source is preserved in the receipt before its explicit replacement. No unobserved proof repair is hidden in this harness.

A rerun that joins workers must rerun all jobs: mixing artifacts across run attempts is deliberately rejected. A changed proof or harness requires a new immutable source commit and request. No local Lean acceptance has been claimed by static harness preparation.
