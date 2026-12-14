# Original endpoint run: historical failure reconciliation

Session: `sess-20261214-0559-qx4d`. Original source: `799c7dd7f2886677f1eb020a5b80d16c00c88f06`.

**The original full gate failed.** [Run 48915267162](https://github.com/tharunekam/math-work/actions/runs/48915267162), attempt 1, [job 150440574150](https://github.com/tharunekam/math-work/actions/runs/48915267162/job/150440574150) completed with failure on December 12, 2026. This packet records the observed failure and preserves the complete available metadata/log evidence. It does not promote compiled support theorems to completed independent kernel acceptance.

## What the actual log establishes

The original gate required 34 ordered commands: the real Formal Conjectures 1052 build, 30 source-module compiles, one independent eight-type/eight-axiom audit, and two separate fresh kernel traversals. The first 32 commands exited zero and took 1453.665 seconds in total. The source manifest assigns 18 modules strict warnings-as-errors and 12 inherited modules their original default warning policy. All 33 actual command argument vectors match the original request and driver.

Command 33 was:

```text
lake env /home/runner/.elan/toolchains/leanprover--lean4---v4.33.1/bin/leanchecker --fresh -v UnitaryEndpointExclusions
```

It timed out after 1800.033 seconds. The driver recorded exit -9, `timed_out=true`, a 1800-second limit, and SIGKILL to its exclusive process group. Both recorded output streams are empty. Command 34, the separate fresh `UnitaryNextSeedBounds` replay, was not reached. The final original summary is `status=failed, success=false, commands=33, objects=62`.

The actual upload log reports 106 files and artifact 16593351015, 70,270,189 bytes. GitHub currently reports the same SHA256:

```text
230f2dbed513305097df03b4cf71f586c06c7ba3df196e72466ee8b4aa6a7609
```

Its original run/head/attempt association and unexpired state are retained in `original-artifacts.json`. **This audit has not downloaded, extracted or independently hashed that ZIP or any native object.** The digest above is the mutually matching API/upload-log identity.

## Preserved evidence

- `original-run.json`, `original-jobs.json`, `original-artifacts.json`: complete response bodies as returned by the GitHub connector.
- `original-job.log`: complete decoded original job log, 59,705 UTF-8 bytes; independently computed SHA256 `654f0999a4ee60c175ade4747e596c32f2d7fedea6f98e1081b9648cfcb00719`.
- `commands-from-log.json`: all 33 parsed original command records, without invented records for the unreached command.
- `controls.json`: exact original source/control paths, Git blobs, UTF-8 byte counts and independently recomputed SHA256 values.
- `reconciliation.json`: machine-readable identities, the gate boundary, reported artifact inventory and explicit limitations.
- `dependency-review.json`: independent static review of the minimal dependency proposal; this has no compiler/kernel verdict.

The 30 compiler stream hash pairs and the type/axiom-audit hash pair match the earlier authenticated 600-second-timeout packet. The original FC build stdout hash differs. This is a comparison of reported digests, not independent examination of the current ZIP's raw streams. The earlier and current runs both remain failed.

## Runtime and source boundaries

The frozen runtime is Lean 4.33.1/compiler 819816b2, Formal Conjectures 9097e2f9, Mathlib 0df444a3 and canonical ancestor commit c402d454. The genuine build target is `FormalConjectures.ErdosProblems.«1052»`. The request, source inventory, eight exact expected types and original success-only authenticator are unchanged.

The original producer archived 30 requested source modules, their 62 native objects/companions, the audit source, the actual Formal Conjectures source, setup records and all attempted-command streams. This producer/log inventory is distinguished from direct archive inspection. It does not include the entire external Init/Mathlib/Formal Conjectures object closure. `FactoredUnitary` uses `import all SuccessorExclusions`, so its private companion must be preserved if any archived objects are reused.

## Minimal dependency proposal

Static inspection finds that `UnitaryOrdinaryPaths` never uses a declaration from its imported `Repeated53Levels`. Its four deepest-ancestor helpers are `mem_pf`, `odd_dvd`, `single_dvd` and `pair_dvd`. Their original proofs use only Mathlib and root R1's proved `prod_eq_two_mul`; they do not require the eight intermediate reductions or their finite certificate tables. `UnitaryNextSeedBounds` directly opens two of those helpers and must follow the same bridge.

That observation supports a source dependency refactor. It supplies no measured speedup or proof acceptance. The genuine unitary-perfect predicate, full unique-53 biconditional, all original hypotheses and original authorship must remain intact, and the new source closure requires its own complete exact-type/axiom/compiler/fresh-kernel gate. The original success-only authenticator is retained unchanged.

No original source, shared ownership ledger, workflow, upstream submission or peer scope is modified by this historical packet.
