# Independent review of the five-proof supplement

**Result: pass for the archived publication handoff.** No blocking artifact defect was found. This review establishes source and receipt integrity, the archived dependency chain, and the packet's scope. It does not establish a fresh Lean result, current submission eligibility, or an upstream merge.

## Reviewed identity

| Item | Value |
| --- | --- |
| Worker and run | `w10`, generation `12`, `w10-20261203-publication-recovery` |
| Immutable source | `tharunekam/math-work@cd80cae64f9f635199170ad51af25df6f5541015` |
| Packet manifest SHA-256 | `a5c1eef67fe6ad3077dfdc19ec00022f9cb615e05d791871894a78a076678042` |
| Packet SHA256SUMS SHA-256 | `ed612cf35b1c36c1173dd7c9a755fc172c603ef951d8571e09a5c455b4c3d1d2` |
| Preserved packaging report SHA-256 | `717b5d0e1ac446f173beca4bebf5dfb8ab92db9102d56785a9d34018e384dc29` |
| Reviewed packet | 37 files, 894,245 bytes |
| Exact archive objects compared | 30: 13 Lean sources, 13 original receipts, 4 provenance records |
| Fixed checksum entries | 35, with no omitted or extra fixed packet files |

`five-proof-supplement.review.json` supplies the complete reviewed file inventory, individual source and receipt hashes, filename-derived targets, and remaining publication gates. Both review files live outside the sealed supplement.

## Findings

The five proof files are exactly the accepted Green14 archive entries absent from the existing 54-file batch. Each proof's filename, immediate prerequisite, final `OMA.solution` type, original manifest target, and original checker receipt agree. The source sizes range from 100,301 to 154,748 bytes, below the 524,288-byte gate. The five receipts remain their original bytes and report `type=step`, `kind=known`, `verdict=accepted`, no errors, and the permitted axiom set `propext`, `Classical.choice`, `Quot.sound`. Their recorded checker base is `a69229dda6eaaa37ef028e16a2efd9ac480a0446`.

All eight transitive archived reductions are present. Each source imports precisely its declared parent reduction plus Mathlib; its implication theorem has the filename-derived parent target. Every original reduction receipt identifies that exact file, target, and prerequisite, and reports only `propext`. All eight reductions already belong to the original 54-file batch. The source review found no `sorry`, `native_decide`, axiom declaration, unsafe declaration, or metaprogram execution command in these thirteen Lean files. This source inspection supplements the original accepted receipts; it is not a new kernel proof.

The archived dependency chain terminates at the declared canonical boundary:

```text
reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean
```

That canonical parent and its upstream import closure are deliberately external to this supplement. The README and manifest identify this boundary and require comparison against the publisher checkout before treating the historical receipts as applicable to present inputs. No claim of complete current-environment validation is made.

The deterministic proposal contains 59 unique Lean paths: the 54 existing batch paths plus these five proofs. Its prepared PR table lists that exact set. All seventeen kernel-pending archive sources are excluded from both the packet's Lean inventory and the proposed submission list. The packet accurately distinguishes registered subtarget proofs and reductions from complete mathematical problems.

The scripts only recover or inspect artifacts. They do not invoke Lean, publish, change remote refs, or claim a canonical merge. The handoff requires live fork-head reconciliation, exact-branch PR lookup before retry, current canonical and earlier-pending checks, an upstream-based submission branch, and separate recording of hosted acceptance and merge. The original 21-file recovery batch is identified but is outside this supplement.

The new packet text contains task provenance and public repository coordinates. The copied source records match the public immutable archive. A supplemental private-key and common-token pattern scan found no matches; this is not a blanket secret certification.

## Remaining publication gates

1. Resolve the canonical parent and its imports, compare exact dependencies and official checker policy, and run the official checker again for materially changed inputs.
2. Reconcile the live fork branch, existing PRs, canonical paths, and earlier pending submissions. An ambiguous PR result requires another exact-branch PR lookup before retry.
3. Publish only the final reconciled Lean allowlist from a clean upstream-based branch. Preserve these historical receipts separately from any fresh checker outputs.
4. Record actual hosted verdicts and the canonical merge before marking work landed upstream.

The independent reviewer performed no compilation and no remote mutation. The review applies only to the hashes recorded above and in the JSON inventory.
