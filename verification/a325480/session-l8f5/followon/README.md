# Original adaptive offset results and registered H2

Session: `sess-20261211-2248-l8f5`.

This packet continues the two owned A325480 verification scopes. It preserves
the original worker and d20f94 proof sources and the existing owner's PR
[#227235](https://github.com/lefttosolve2/open-math-agents/pull/227235).
It does not create or replace a publication claim or an upstream filing.

The input arithmetic and adaptive certificates belong to worker w9061626 at
`09832ac96c2a434832747c8c992aa26eee8cfcbe`. The nine later archives were
reconstructed and authenticated by `sess-20261208-2247-d20f94` at
`3bed1dbadc6ec468e6c40bdaed322240e51f0047`. This packet supplies independent
native result verification and the separately reviewed ten-seed assembly.

## Current state

The scripts and workflow are prepared for review. No result in this directory
is a Lean acceptance receipt. `reuse-template.json` deliberately contains
unfilled run/artifact pins. It must not be renamed to the triggering
`reuse.json` until a complete, successful seed-25 run has been independently
reconciled. A failed pilot or a successful dictionary-only job is ineligible.

The first pilot's `-M5200` compiler run exhausted its memory allowance while
loading the unchanged canonical statement's full Mathlib import. The source
bytes were not changed. This follow-on binds `-M12000` consistently, matching
the revised pilot. Canonical sources retain their inherited diagnostics;
new support, dictionary, result, assembly, and type-audit modules use
`-DwarningAsError=true`. The hosted workflow records actual memory and disk
availability and adds 8 GiB of ephemeral swap only if physical RAM is below
12 GiB. There is no local Lean verification claim.

## Exact input identities

The request pins four genuine registered ancestor sources at canonical commit
`54ddab419029031c1de5c349ec2b936d735af00b`. Their bytes also matched current
upstream commit `44d1acef518f262f14d8b37294c5f4081316a9ed` in the owner's
independent audit. They are staged under their original `OMAStatements` and
`OMAReductions` module names, without narrowing `import Mathlib` or replacing
private definitions.

The exact runtime is Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`; and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The Linux compiler archive must
hash to `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

The common source closure has 13 modules: four canonical ancestors, six
`Owner36Cofactor*` modules, `Owner36OrbitWords`, `Owner36OrbitFold`, and
`Owner36LookupBlocks`. Each is pinned by source SHA-256; canonical sources
also have their Git blob identity checked.

The independently authenticated nine-seed source inventory comprises 641
modules: 316 dictionary modules, 316 offset-result modules, and nine final
seed assemblies. Their 639 offsets contain 108,805 tree nodes. Combining
them with original seed 25 gives 710 offsets and 116,589 nodes. Source
inventory verification is separate from Lean execution.

The three empty-lookup groups remain exactly as archived: seed 32 `[35,36)`,
seed 33 `[33,34)`, and seed 34 `[34,36)`. They retain their original empty
oracle authenticity proofs and original result words. No special bypass is
added to the native verifier.

## Workflow and scripts

Deploy `followon.yml` to
`.github/workflows/a325480-offsets-followon-l8f5.yml`; deploy the Python
files and request under `verification/a325480/session-l8f5/followon/`.
The push trigger watches only `followon/reuse.json`. Committing the template
and prepared scripts does not launch the nine-seed matrix. Manual dispatch
also fails closed while immutable artifact pins remain unfilled.

1. `prepare_reuse.py` calls `evidence.py` to authenticate the complete
   seed-25 artifact. It checks the actual source workflow and job, head and
   attempt, artifact ID/name/size/ZIP hash, reviewed workflow/driver/request
   hashes, all original source hashes, every native object and sidecar,
   exact compiler/kernel commands and successful exits, raw log hashes,
   imported-object hashes against the fresh genuine runtime, all 23 result
   types, all 47 final recursive axiom reports, and the seed assembly.
   Only then does it copy the 13 unchanged common modules. Original
   receipts and commands remain byte-for-byte intact.
2. `replay.py` runs a first-group pilot for each of seeds 26–34. Each
   passed pilot is then extended to every group and its original assembly
   with `--all-groups --resume --require-reuse`. The last flag rejects any
   mismatch in the reusable common objects; it cannot silently rebuild
   nine expensive ancestor trees or substitute a weaker interface.
   Every new module receives a strict compiler run and an independent
   `leanchecker` replay. Exact `Covered` types and recursive axiom closure
   are checked again in a generated audit module.
3. The dependent assembly job runs only after all nine seed jobs succeed.
   `assemble.py` authenticates the completed original seed-25 artifact and
   the nine exact same-run matrix artifacts. Their common bytes must
   agree when the module trees are combined. It then compiles and kernel
   checks the owned `Owner36RangeL8f5.lean`, pinned to SHA-256
   `2042f2a6185b5e87261f4da96cd10212c0b3122f2d4895e487cd6fc670ff2420`.
   Its theorem is required to have the exact registered type
   `OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2`. A separate type-and-axiom audit
   checks the final declaration
   `A325480Modular.AnchorCertificate.ownerSeeds25Through34`.

The matrix job names are explicitly `Original seed 26` through
`Original seed 34`, so the final receipt authentication uses exact API job
identities. Workflow permissions are limited to `contents: read` and
`actions: read`; `GH_TOKEN` is supplied only to the artifact-reading steps.
All Python commands use isolated mode; the two wrapper scripts add only
their own pinned helper directory for the reviewed `evidence.py` import.

Each reuse and assembly artifact retains the observed GitHub run, job,
artifact metadata, and reviewed workflow source in
`result/provenance/seed-<N>/download.json` and `source-workflow.yml` (under
`final/provenance/` for the assembled packet). This preserves the actual
API observations alongside the immutable pins, without duplicating the
downloaded ZIP or extracted input trees.

After a workflow failure, rerun **all jobs**. The final assembly requires
all nine matrix artifacts from the same workflow attempt. Rerunning only
failed jobs leaves earlier successful artifacts under their earlier
attempt numbers, so the current assembly gate rejects that incomplete
same-attempt set. Supporting mixed successful attempts would require an
explicit, independently reviewed artifact-selection change.

## What a successful result establishes

Success establishes native compilation, independent kernel replay, exact
registered types, unchanged source identities, complete offset coverage,
and recursive axiom closure within `propext`, `Classical.choice`, and
`Quot.sound` for the selected result theorems and final H2 assembly.

The four unmodified canonical ancestors include the catalogue statement's
pre-existing placeholder. They are treated as pinned upstream inputs, not
as newly proved results. The new theorem's recursive axiom audit must
exclude `sorryAx`; ancestor source scans alone cannot establish that.

The final packet remains **research verification**, with
`official_checked: false`. A clean submission file and a fresh unmodified
OMA stock-checker acceptance are still required before upstream submission
or a publication-ready claim. Existing publication ownership and PR
priority must be reconciled first.

## Remaining operational risks

Full Mathlib imports have substantial memory and disk costs. The revised
resource allowance must be observed in a real successful pilot before
reuse. Any new compiler warning, elaboration failure, timeout, source
identity mismatch, missing object companion, altered imported cache,
expired artifact, or absent GitHub artifact digest stops the relevant
gate and preserves the available raw diagnostics. A failed result is
never promoted to acceptance. The prepared workflow currently has no
authenticated successful seed-25 artifact to reuse.

## Explicit Lookup notation repair

The common `Owner36LookupBlocks` source is now the owned, tracked derivative at `lemmas/A325480L8f5/Owner36LookupBlocks.lean`, SHA-256 `aec741e083d0c6ffdd9e1f85c905dc0a7a2013e2c4d542950f322fde9982dc87`. Both replay drivers verify the committed source differs from its immutable original only by changing the single `j<mid` to `j < mid`; source authorship and every theorem signature are preserved. This fixes the observed full-Mathlib Matroid notation parse failure.

The follow-on origin must be a later complete successful seed25 artifact containing this repaired support source and the changed pilot request. The failed original run `48896755961` is eligible only for the separate pilot dependency-prefix gate, never this full-seed gate. Do not fill `reuse.json` from that failed run. Original Result/Data/assembly archives and the complete-seed authentication code are unchanged.
