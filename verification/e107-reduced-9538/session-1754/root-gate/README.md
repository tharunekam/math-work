# Registered H2 assembly: inert artifact-reuse verifier

Session: sess-20261214-0557-1754. Scope: e107_registered_h2_integration_1754.

**Preparation only. No new Lean theorem or upstream acceptance is claimed.**
The request has `enabled: false`. All four peer source interfaces are now pinned; all four accepted quadrant
artifacts and the final two source byte identities remain unbound. Python syntax and the
disabled/wrong-schema/path guards were exercised locally; no Lean process ran.

This gate consumes read-only quadrant results from the separately owned 8f15
(Q1/Q2) and 5a57 (Q3/Q4) scopes. It never launches a subgroup stock check. Its
only new proof commands, after every reuse guard passes, are two strict Lean
compilations and two separate `leanchecker -v` invocations. Imported objects
are explicitly reused; this is not a fresh traversal of their whole kernel
closure. A current unmodified official checker on eligible submission files
remains a separate publication obligation.

## Fixed inputs

- The repaired Root is the 322,143-byte peer source e1ad997a..., module
  `OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2`.
- The literal target is
  `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2`.
- The source inventory at 68ec8b6a records 52 stock candidate files. It does not
  assert stock acceptance. This verifier's proposed reachable native graph has
  six canonical ancestors, Root, four conditional quadrant reducers, eleven
  subgroup reducers, 36 namespaced leaves, eleven subgroup closures, and four
  unconditional quadrant assemblies: 73 reused modules, then two new modules.
  Reconcile that count against actual peer exports before enabling.
- Exact runtime pins and all four real peer source bindings are in request.json.
  The existing Group256 live gate uses gate/rebound/request.json; its neighboring
  gate/request.json is an obsolete old-Root baseline. Historical Group366
  objects require coherent recompilation against the repaired Root in Q2.

## Bind an actual quadrant result

Each quadrant object must contain:

1. Its exact Lean module, theorem, registered Root.Hn target, source commit,
   repository path and full bytes/SHA-256/Git-blob identity.
2. `artifact`: actual run_id, attempt, workflow_id, job_id, head_sha, artifact_id,
   name, bytes and SHA-256 from independently fetched terminal GitHub metadata.
3. `acceptance_report`: committed path and bytes/SHA-256/Git-blob identity of the
   independently authenticated original-result report, plus accepted_pointer
   and artifact_sha256_pointer (arrays of literal JSON object keys).
4. `receipt`: exact original ZIP member, bytes/SHA-256/Git-blob identity, and
   complete_pointer into its JSON. Its actual github_run_id, github_run_attempt,
   github_sha and runtime must match the pinned run and runtime. receipt_runtime
   preserves that complete runtime object verbatim.
5. `exports`: only the complete reachable native closure needed by this quadrant.
   Each row has module, imports, record_pointer into the original receipt,
   source (original ZIP member plus byte identities), and objects (a map from
   each actual .olean* basename to original ZIP member plus byte identities).
   record_pointer must select the source/objects/imports/complete record from
   the authenticated artifact. Canonical seed rows set canonical_seed=true and
   select the original native_canonical_inputs entry instead. No synthetic
   passing records may be inserted. If a peer's actual receipt schema differs,
   adapt and independently review this inert driver before activation.

The verifier reads originals at artifacts/quadrant1/... through quadrant4/...:
artifact.zip, artifact.json, run.json, and jobs.json. It checks API linkage,
terminal run/job status, the API digest, the ZIP digest, original report binding,
receipt linkage, every selected source/object byte, complete .olean* families,
and exact native direct-import object bindings.

The order of request.quadrants selects the common prefix (Q1 first). For a
duplicate module it chooses the first authenticated family and records any
discarded differing family. A unique module built against a different chosen
dependency is marked for rebuilding; the mark propagates only through its
dependents. On incompatibility the gate exits 3 with a source-bound rebuild
list, before any new Lean compilation. It does not recompile unrelated groups.
Conflicting source identities reject outright.

## Preparing the hosted runtime

Use read-only repository/Actions permissions and pinned checkout actions.
Download only the four bound original artifacts; verify before reuse. Prepare
the exact Lean 4.33.1 archive and Formal Conjectures 9097e2f9/Mathlib 0df444a3
runtime recorded in the request. The first canonical ancestor imports exactly
`FormalConjectures.ErdosProblems.«107»`. A clean job needs that pinned runtime
module built after cache setup; this is runtime setup, not a subgroup proof
rerun. Preserve the setup commands/logs. The supplied driver does not download
or build the runtime and deliberately does not activate a workflow.

Once all fields are bound and the exact driver/source/request are independently
reviewed, the proposed command is:

```sh
python3 -I root-reuse-check.py \
  --request request.json \
  --evidence /absolute/evidence-checkout \
  --artifacts /absolute/original-artifacts \
  --formal /absolute/formal-conjectures \
  --lean-bin /absolute/lean-4.33.1-linux/bin \
  --output /absolute/new-result-directory
```

Exit 0 means only native registered-H2 assembly acceptance; exit 1 means rejected
or incomplete; exit 2 means the shipped disabled request; exit 3 means coherent
rebuilds are required. The result always records that no upstream submission or
official checker acceptance was performed.

## New exact audit source

The source file named by request.audit must equal the driver's deterministic
audit text: import the new assembly, check all four exact Root.Hn terms, the
literal four-premise Root.main type, all 990 refutations and the exact registered H2 result. It
contains seven type examples and seven ordered named axiom reports (Root.main,
the four quadrant theorems, all_refuted and closed), each limited to propext,
Classical.choice and Quot.sound. The source is checked against the committed
file before execution, and output locations/line positions are checked.

Archive the complete new result, raw command streams, all copied transitive
native source/object families, setup/runtime metadata, and exact control files.
Authenticate the actual artifact independently before changing the ledger to
PROVED. Preserve every original geometric/certificate author and all peer
ownership. The research assembly's custom native imports do not make it an
eligible standalone upstream proof.
