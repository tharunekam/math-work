# Independent actual hosted review: A343411 H1

**Verdict: PASS.** The actual hosted unmodified official checker accepted the exact previously reviewed proof of `oeis-a343411.R1.H1`. This review inspected the archive contents directly; it did not substitute a generic auditor's output for inspection and performed no new Lean run or remote call.

## Exact run and artifact binding

| Item | Exact identity |
|---|---|
| Proof-source commit **S** | `8dff49d65f710fc5142ddf2c9920fb019134f5c9` |
| Workflow/request commit **W** | `9d0044e4f0452e3254f12d2b11dfe1dc784bc86c` |
| Proof SHA256 / bytes | `3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f` / 10,614 |
| Proof Git blob | `62312e03117952479fe7d23923831a491ba3a50a` |
| Request SHA256 | `97cf6fe77a0f879b878324075d9dfea4de54e6fe6d6b17077187cf904b8f8de0` |
| Actual run / job / attempt | `46401311653` / `141788213076` / `1` |
| Artifact ID / compressed bytes | `15369529496` / 11,688 |
| Authenticated archive SHA256 | `8db5cac719fbf8d898ebb51e0f2137553c50b0f76572f5ad13e6f6e782f112ad` |
| Actual compiled SHA256 / bytes | `ab818a478f94c89a863680856aaea125ca17c1816817b30b0be1c12fa96fa5e6` / 10,707 |

The controller supplied authenticated GitHub observations in `run-evidence/a343411-metadata/EXPECTED.json`. This reviewer independently checked their run/job/attempt/artifact relationships against the archive, source and request. The [actual run](https://github.com/tharunekam/open-math-agents/actions/runs/46401311653) and verify job are completed/successful. The run, job and artifact bind W; the request and actual source validation bind S. W and S are explicitly distinct.

The archive matches the authenticated size and digest. All **22 archive files** have safe unique paths, and all **21 checksum entries** match their actual bytes and cover every nonmanifest file. The archived proof and request equal the frozen local reviewed bytes, including both SHA256 and Git blob identities.

## Actual compilation, guard and axioms

Official lint identifies `OMA.solution`, exact target `OMA.R_oeis_a343411_R1.H1`, the prescribed reduction import and no skipped axiom declaration. The actual lint, import build, proof invocation and official checker all record exit code **0**. The official verdict and final result both say **`accepted`**, with `guard_bytes_verified: true`.

The archived guard is exactly:

```lean
example : _root_.OMA.R_oeis_a343411_R1.H1 := _root_.OMA.solution
```

Independent byte reconstruction verifies that the actual compiled file consists of the frozen source followed only by the official guard and `#print axioms OMA.solution`. Its independently computed SHA256 matches the actual proof-invocation record.

The complete proof log is one report:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Its independently parsed axiom set matches `axioms.json`, the official verdict and the final result. There is no `sorryAx` or compiler error in the target proof log. The build/proof invocation timestamps fall inside the authenticated verify job.

The import build does warn that the known unfinished **parent statement** uses `sorry`. This was inspected explicitly. The actual transitive axiom report for the proved H1 theorem excludes `sorryAx`; the H1 proof does not inherit that placeholder.

## Provenance, unchanged checker and cache hit

Actual validation identifies the original reduction blob `0976990df6febd83f3b25b0c43973fa130f4d99a`, agreeing with the independent literal-source review. Its driver hash is the reviewed `71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c`, and its workflow hash is `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`.

The official checker remains commit `e191f84ed55c2358d609a1160837cbc1397e06bd`; all three recorded checker hashes equal the independently inspected pinned references. Frozen verifier commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, verifier/logger hashes, catalog hash and formal-conjectures manifest hash match the accepted baseline. The archived forwarding logger is byte-identical to its frozen reference.

The actual environment is Lean **4.33.1**, compiler commit **`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`**, with the pinned formal-conjectures/Mathlib setup and all nine package revisions matching the independently audited environment. Build, proof and provenance record one Lean thread.

This was an **exact cache hit**. `setup.log` records the cache restoration; the cache-save step is correctly skipped and `elan-init.sh` is absent. Every acceptance and evidence step succeeded. The omitted bootstrap script is consistent with the reviewed workflow, while actual compiler/dependency identities are still checked and recorded.

The verification key was independently recomputed as `faf55a9d483f9841ecdbc8d0fbf0ad94d50e42d0661952d8b3142db4724dc1aa` and agrees across the request binding, validation, provenance and final result.

## Scope and remaining owner actions

No material source or actual hosted-evidence issue remains. `HOSTED_INDEPENDENT_REVIEW.json` records the exact member hashes, direct checks, selected authenticated metadata and review limits.

This establishes actual official-checker acceptance of the original finite H1: every natural n with **1<n≤200** has the required positive x,y,z and natural w representation. The n=0 and n=1 implications remain vacuous as in the original statement. H2 and the unbounded parent conjecture are not proved here.

Catalog publication, exact-head proof-PR acceptance, merge confirmation and coordinator reconciliation remain separate owner actions. The archive itself correctly records prepublication verification scope.
