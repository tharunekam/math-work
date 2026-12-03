# A267861 H1: independent review of actual hosted verification

**PASS.** The actual hosted artifact establishes that the unmodified official checker accepted the exact `oeis-a267861.R1.H1` proof identified below. No corrective finding remains in this review. This is a prepublication verification record; it does not assert PR acceptance or merge, H2, or closure of the parent conjecture.

## Exact binding

| Item | Observed identity |
| --- | --- |
| Repository | `tharunekam/open-math-agents` |
| Target | `oeis-a267861.R1.H1` |
| Proof path | `proofs/oeis-a267861.R1.H1.lean` |
| Proof source S | `5da563a78bda37670a3f61af7d41efb95687aa82` |
| Workflow commit W | `95cd0a5e3a8840e811aaa9efec960f58e4f335ab` |
| Proof SHA-256 | `ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd` |
| Proof Git blob | `1c6f715ec85b7a8e9df0353e81bf1a86770363da` |
| Request SHA-256 | `84796a85c4d13e96ccc71954ed46100ced7ffb7ba03103e643b8d5e3b4881e87` |
| Request Git blob | `c63bf859696d6c6ecad7e17026021b8ca2273b48` |
| Run / job / attempt | `46409554062` / `141816590933` / `1` |
| Artifact | `15375864512`, 20,065 bytes |
| Archive SHA-256 | `dadaabb91970904fc1c8e81d960a5c5e90ad5861ef8f0ac8175406f58c847972` |

## Independent examination

The controller supplied authenticated GitHub run, job and artifact metadata in `run-evidence/a267861-metadata/expected.json`, together with the original downloaded ZIP. I examined the actual archive members, JSON evidence, source and compiler logs directly, then ran the separate fixed-scope `audit_actual_runtime.py`. The resulting `HOSTED_INDEPENDENT_CHECK.json` records the verified payload hashes and bindings. I did not read or import the controller's `AUDIT.json`, run the reusable runtime auditor, execute Lean, or make remote calls. Authentication of the supplied GitHub metadata and prior source-commit readback remains the controller's trust boundary.

The independently hashed archive has a valid CRC and exactly 22 unique, safe ordinary-file payloads. All 21 `SHA256SUMS` rows match and cover precisely every payload except the checksum file itself. `source.lean` equals all 61,377 bytes of the frozen local proof; `request.json` equals the frozen request. The request, validation and provenance bind source S separately from workflow W. The verification key was independently recomputed, while preserving the separate source-commit binding required because that key deliberately excludes S.

The authenticated run and job identify attempt 1 at W, with the expected owner repository, push event, branch, workflow and successful required steps. The artifact was uploaded during the same successful job. The owner driver and workflow hashes match the reviewed local bytes; frozen verifier E is `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, and checker C is `e191f84ed55c2358d609a1160837cbc1397e06bd`. All three official checker hashes, the frozen verifier and logging-shim hashes, and the exact reduction blob `4d38beda0ec0541fc844319e9b2cdffd5c7787d3` match their frozen references.

The actual environment reports Lean **4.33.1** at full commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. All nine dependency commits, the Formal Conjectures commit and manifest, catalog identity, and elan identity match the pins. This was a cache hit: the optional bootstrap script is absent, while the setup record and required compiler/dependency identity checks are present. A fixed 23-file assumption was not used.

## Exact compiled target and actual outcome

The archived guard is literally:

```lean
example : _root_.OMA.R_oeis_a267861_R1.H1 := _root_.OMA.solution
```

The compiled submission is exactly the frozen proof, one newline, this guard, and `#print axioms OMA.solution`. Its SHA-256 is `69fef72bfbad727e2d59801974484ff83fb5f9f65e14569d4fc193a5a98d77e5`; the guard SHA-256 is `489403e8760e3b153f05e1cf6a675554d4ef3298af861e0b7ed8ecb41b66bb6c`. The proof-invocation record binds the same compiled bytes and actual Lean invocation.

All four actual exit records are zero: static lint, the official checker, prerequisite build, and Lean proof compilation. The official verdict identifies the exact target and proof path and reports acceptance. The actual proof log states:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The parsed axiom record, verdict and result agree on exactly this allowed set; `sorryAx` is absent from the compiled solution closure. The prerequisite build warns that the pre-existing parent catalog statement uses `sorry`. That warning concerns the imported parent placeholder: the exact root-qualified H1 guard and actual solution axiom closure are the relevant checks, and both pass.

## Scope and preserved credit

H1 is the literal finite claim for every natural `n` with `1 ≤ n ≤ 1000`: there are natural `t,u,v,w,x,y,z`, with `t ≤ 1`, `u ≤ v` and `v > 0`, satisfying

```text
n = 2*t + u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4.
```

The separate exact-source/arithmetic review in `REVIEW.json` remains unchanged and is bound by hash in this review's JSON. The source credits `@prathameshnium`, and the parent formalization credits `@Interne52105110`; this verification does not claim mathematical novelty. H2 and the unrestricted parent conjecture remain outside the result. Controller publication, PR acceptance and CONTROL transitions are separate steps.
