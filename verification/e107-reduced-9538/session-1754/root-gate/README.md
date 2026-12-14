# Registered H2 assembly: inert artifact-reuse verifier

Session: sess-20261214-0557-1754. Scope: e107_registered_h2_integration_1754.

**Preparation only. No new Lean theorem or upstream acceptance is claimed.**
The request has `enabled: false`. Four peer source interfaces and the two final
source files at 02debd1b are pinned. All four accepted quadrant artifacts, one
coherent canonical stock cohort and trusted runtime setup evidence remain
unbound. Local checks cover Python syntax and refusal/provenance guards, plus
exact byte equality of the six-contract Audit. No Lean process ran.

This gate consumes read-only quadrant results from the separately owned 8f15
(Q1/Q2) and 5a57 (Q3/Q4) scopes. It launches no subgroup stock check. After all
reuse guards pass, its only new proof commands are two strict Lean compilations
and two separate `leanchecker -v` invocations. Imported objects are reused;
their full kernel closure is not freshly replayed. A current unmodified official
checker on eligible submission files remains a separate publication obligation.

## Fixed inputs

- Repaired Root: the 322,143-byte peer source e1ad997a..., module
  `OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2`.
- Literal final target:
  `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2`.
- The 52-file source inventory at 68ec8b6a is **planning metadata only**. This
  driver checks its bytes but does not cross-map stock candidates to native
  exports and does not assert stock acceptance from that inventory.
- Proposed native graph: six canonical ancestors, Root, four conditional
  quadrant reducers, eleven subgroup reducers, 36 namespaced leaves, eleven
  subgroup closures and four unconditional quadrant assemblies: 73 reused
  modules, followed by two new modules. Reconcile actual exports before enabling.
- Group256's live gate uses gate/rebound/request.json. Its neighboring
  gate/request.json is an obsolete old-Root baseline. Historical Group366
  objects require coherent recompilation against repaired Root in Q2.
- Exact runtime, peer and final source identities are in request.json.

## Bind each actual quadrant result

Each quadrant object contains its exact module, theorem, Root.Hn target and
source identity, followed by these currently unbound fields:

1. `artifact`: actual run_id, attempt, workflow_id, job_id, head_sha, artifact_id,
   name, bytes and SHA-256 from terminal GitHub metadata.
2. `acceptance_report`: committed path and bytes/SHA-256/Git-blob identity of an
   independently authenticated original-result report, plus accepted_pointer
   and artifact_sha256_pointer (literal JSON-key arrays).
3. `receipt`: original ZIP member and byte identity, plus complete_pointer.
   Actual github_run_id, github_run_attempt, github_sha and full runtime must
   match the real run. receipt_runtime preserves that runtime object verbatim.
4. `exports`: only the reachable native closure. Each row contains module,
   imports, record_pointer, source, and objects. Each object entry identifies
   one actual .olean* basename, original ZIP member and complete byte identity.

Source bytes may be in the authenticated ZIP (`source.member`) or the pinned
evidence checkout (`source.path`). In both cases their identities must equal
the genuine source record inside the accepted receipt. This matters because the
observed Q1 gate retains reused objects but need not copy every reused source
into its result ZIP. No synthetic successful native records are inserted.

Fresh candidate rows select their genuine source/objects/imports/complete record.
Observed Q1 reused rows instead set record_kind=accepted_quadrant_reuse and
origin_group. Their exact record_pointer is
[\"prerequisites\", origin_group, \"selected_modules\", module]; selection_pointer
is [\"reused_modules\", module]. Source/import metadata comes from that actual
forwarded original record, and selected group/object families must agree.
Canonical seed rows set canonical_seed=true and are handled by the separately
accepted stock-cohort boundary below. Other peer receipt schemas require an
explicit, reviewed adapter before activation.

The driver reads artifacts/quadrant1/... through quadrant4/...:
artifact.zip, artifact.json, run.json and jobs.json. It checks terminal run/job
linkage, API and ZIP digests, independent report binding, receipt linkage,
every selected source/object byte, complete .olean* families and exact native
candidate direct-import bindings.

The request order chooses the common prefix, Q1 first. Duplicate module sources
must agree. Differing unused binary families are recorded. A selected module
compiled against a different selected dependency is marked for rebuilding; the
mark propagates only to dependents. Exit 3 includes a source-bound rebuild list
before new Lean compilation. The driver does not rebuild unrelated groups.

## Canonical stock prefix: explicit trusted boundary

Existing accepted subgroup artifacts record each canonical source and full
object family under stock[stage].modules and native_canonical_inputs, but omit
native canonical import-edge metadata. The driver does not invent those edges.

`canonical_cohort` remains null until an independent reader authenticates all
six selected canonical families together in one successful stock stage from
one original artifact. The spec has quadrant_index, report (path plus complete
byte identity), and origin_binding_pointer into that quadrant's genuine receipt.
For the observed Q1 schema the original binding is under
prerequisites/group163/request/acceptance.

The pinned report schema is e107-reviewed-canonical-cohort-v1. It must contain
complete, accepted, coherent_single_stock_prefix, stock_stage_accepted and
runtime_boundary_accepted, all true; a nonempty stock_stage; the exact
quadrant_artifact_sha256 and runtime_setup_sha256; origin_binding copied from
the genuine nested receipt; and canonical mapping every one of the six module
names to {source, objects}. The origin binding includes the actual original
archive_sha256 and summary_sha256. Those six complete families must equal the
ones the gate chose, and all must come from the designated quadrant artifact.

This is reuse of an already accepted stock prefix and trusted standard runtime.
It is neither a fabricated native edge inventory nor a fresh closure replay.
Absent such evidence is a blocker even if all six source hashes agree.

## Trusted standard runtime setup

Use a clean official Lean 4.33.1 archive with the recorded SHA-256 and exact
Formal Conjectures 9097e2f9/Mathlib 0df444a3 dependency lock/cache. The first
canonical ancestor imports `FormalConjectures.ErdosProblems.«107»`; prepare that
pinned original module after cache setup. Preserve actual setup commands/logs.

`runtime_setup` remains null. Its future report and recipe entries each carry
path plus bytes/SHA-256/Git-blob identity. The report schema is
e107-reviewed-runtime-setup-v1. It must be independently reviewed and contain
complete, accepted, official_archive_digest_verified, clean_standard_runtime,
pinned_dependency_cache and original_formal_module_built, all true; runtime
equal to the request; the actual lean_archive_sha256; recipe equal to the
bootstrap's byte identity; and nonempty actual commands, each with argv,
completed=true, exit_code=0 and stdout/stderr paths and identities.

The driver checks those exact evidence bytes, archives the original recipe,
receipt and streams, checks installed executable hashes and clean pinned
repository/package revisions, and records TRUSTED_STANDARD_RUNTIME explicitly.
It does not independently reconstruct every standard Lean/Mathlib object or
require a full Mathlib object-tree snapshot. The setup report is evidence from
an actual reviewed clean bootstrap, never an assertion generated to bypass one.

No workflow is activated here. Once all real evidence and receipt adapters are
bound and independently reviewed, the proposed command is:

```sh
python3 -I root-reuse-check.py \
  --request request.json \
  --evidence /absolute/evidence-checkout \
  --artifacts /absolute/original-artifacts \
  --formal /absolute/formal-conjectures \
  --lean-bin /absolute/lean-4.33.1-linux/bin \
  --output /absolute/new-result-directory
```

Exit 0 means native registered-H2 assembly acceptance only; 1 rejected or
incomplete; 2 disabled; 3 coherent rebuilds required. Exact executing request and
verifier bytes are archived and fingerprinted even in disabled/error receipts.
No upstream submission or official checker acceptance is performed by this gate.

## Exact public audit

The only new exported theorem is E107RegisteredH2_1754.closed, with no parameters
and the exact registered H2 target. The optional all_refuted export was removed:
the peer's internal E107Copy91.Refuted is private and is not a public interface.

The Audit file must equal the deterministic text: import the new assembly;
six one-line type examples for Root.main, four exact Root.Hn closed terms, and
the registered H2 closed result; then paired #check/#print axioms for those six
constants in the same order. The driver expects twelve information diagnostics
and six ordered source-positioned axiom reports, allowing only propext,
Classical.choice and Quot.sound. Audit identity is 1,586 bytes,
519a4211053032651dea7b5bd4448dbf5af9176460a857ae16c6ad25eb86de57.

Archive the new result, raw streams, copied native sources/object families,
original artifact identities, runtime setup evidence and exact controls.
Authenticate the real result independently before changing the ledger to PROVED.
Preserve all certificate authors and peer ownership. The research assembly's
custom native imports do not make it an eligible standalone upstream proof.
