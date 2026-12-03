# A275656 H1: independent actual hosted-evidence review

**Verdict: PASS. The actual pinned official checker accepted the exact independently reviewed finite H1 proof.** This conclusion follows from direct inspection of the original downloaded archive and actual metadata, including compiled bytes, guard, four successful exits and the complete transitive-axiom report. It does not rely solely on the workflow's green status or the reusable auditor's output.

## Actual identities

| Role | Identity |
| --- | --- |
| Repository and target | `tharunekam/open-math-agents`, `oeis-a275656.R1.H1` |
| Proof source S | `664e9ad7eb46288a9344fe949067646072351a60` |
| Workflow/request W4 | `258de12509cd6d40875ab11e3db9e1d9133ddc54` |
| Actual run | `46413906451` |
| Actual job / attempt | `141837215250` / `1` |
| Actual artifact | `15376536162` |
| Archive bytes | 11565 |
| Archive SHA-256 | `ea545839aae498d909a96126ce2db5b87ffe75f4a6bc7e7db7364b52c0b2c896` |

The controller authenticated the run/job/artifact observations and download supplied under `run-evidence/a275656-metadata/`. I independently checked the local original ZIP against those observations, without a new remote request. Run and job name the exact W4 and first attempt; the artifact name, run ID, head and digest match them. The proof source S remains distinct from W4.

The actual job and every required step completed successfully. The only skipped step is the cache-save step after restoring the exact cache. The final **Require acceptance for the pushed proof** step succeeded.

## Archive integrity and exact compiled proposition

The ZIP has exactly 22 unique safe regular-file payloads, valid CRCs and 21 complete SHA-256 entries covering every payload except the checksum manifest itself. Every checksum matches the exact in-memory archive bytes. No member was extracted or executed during this review.

`source.lean` is byte-for-byte equal to the frozen 10751-byte proof:

- SHA-256 `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0`.
- Git blob `32e868cd2bc45ad7e32ad61b4cd17186292ef291`.

`request.json` is byte-for-byte equal to the reviewed request, SHA-256 `a0ad36860635f0f85f4b84a4c8618da227f9e5b81a9309f43bc3bf61bf952822`, Git blob `496f92140811c90140300615fe5892a737e475a6`. Its verification key independently recomputes to `09cfc186410d21628df549f473db0bc14b141b504640587507a517b925b83b5f`.

The exact compiled submission is the frozen source followed only by the original checker protocol:

```lean
example : _root_.OMA.R_oeis_a275656_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

The complete reconstructed compiled bytes equal `compiled-submission.lean` and its actual invocation digest. The compiled file has 10844 bytes, SHA-256 `0d3c0096a1bd82e9d107f14d3e8f744a0a9b54c3e9e91a138708df0c29b4dda1`. The separately recorded guard SHA-256 is `379c9e948af843dac4994abab567a77a668ed616aeb1e7b1b4c43256c1819a9c`.

Actual validation binds the exact reduction path and blob `09b71544e25514078575e140b5f17aac66acd2fd`. The actual lint and accepted verdict identify the canonical proof path, exact H1, `OMA.solution`, intended reduction/import, polarity and step type, with no errors or axiom bypass.

## Compiler, dependencies and unchanged checker

The actual compiler reports Lean **4.33.1**, full commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The complete environment JSON is byte-identical to the previously independently audited A343411 environment, including all nine dependency revisions and Lean/Lake/Elan versions. Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The catalogue and formal-conjectures manifest hashes also match that established baseline.

The actual official checker commit is `e191f84ed55c2358d609a1160837cbc1397e06bd`. All three checker-file hashes equal the frozen original constants. The verifier commit remains `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`; its recorded file hashes and the archived logging wrapper bytes match the reviewed originals. The owner driver is exactly `ce59299ecead9722250b36a955d206bb147f9c8470ec1223471cf95b693a40c4`, and the workflow is exactly `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`.

The setup log explicitly records an exact cache restoration followed by compiler/dependency checks. The optional `elan-init.sh` is absent on this cache-hit path; this is consistent with the observed workflow and successful identity-check step.

## Actual acceptance and axiom closure

| Actual operation | Exit |
| --- | ---: |
| Original lint | 0 |
| Reduction/import build | 0 |
| Submitted proof compilation | 0 |
| Unmodified official checker | 0 |

The build and proof invocation arguments identify the intended reduction and the actual Lean submission. Their timestamps fall in order within the authenticated job. Proof compilation ran from `2026-11-30T12:09:08.925308+00:00` to `2026-11-30T12:09:13.009083+00:00`.

The actual complete proof log is exactly:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The official verdict, separate axiom record and final result agree: accepted, guard bytes verified, and only these three permitted axioms. There is no `sorryAx`. The import build does report the pre-existing parent theorem's `sorry`; that warning was inspected rather than ignored. It does not occur in the actual solution's dependency closure.

## Scope and retained evidence

This establishes actual hosted verification of the finite registered H1, covering n = 1 through 200 with the exact natural-number and ordering conditions. The existing @dogaozden credit is preserved. H2 and the unrestricted parent are not established here.

The detailed independent record is `HOSTED_INDEPENDENT_REVIEW.json`, including all payload hashes and compiler/dependency identities. I did not invoke the reusable auditor or rely on its `AUDIT.json`, rerun Lean, fetch remotely, mutate CONTROL or publish anything. PR `check-proof`, merge and coordinator acceptance remain separate repository gates.
