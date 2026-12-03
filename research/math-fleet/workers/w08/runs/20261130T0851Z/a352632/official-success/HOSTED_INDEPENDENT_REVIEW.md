# A352632 H1: independent review of actual hosted evidence

**PASS.** The actual unmodified official checker accepted the exact frozen proof of `oeis-a352632.R1.H1`. I independently inspected the downloaded archive and its actual records, then ran the repaired auditor after its separate final review passed. This establishes observed kernel and official-checker acceptance for the finite leaf; it does not establish catalog PR acceptance or the unbounded parent.

## Exact artifact and source binding

- Repository: `tharunekam/open-math-agents`.
- Actual run: [46396742067](https://github.com/tharunekam/open-math-agents/actions/runs/46396742067), job `141787008557`, attempt `1`; both completed successfully.
- Proof source S: `d98a7773040110c6919231dd0a0d5f8b86dfcd6a`. Workflow/request commit W: `1122ab2fa2e14952970db3f722d1341078370d31`. These are distinct and consistently bound throughout the archive.
- Proof SHA-256: `c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258`; Git blob `93cbf7a9a8f14fc1a6b31c00e1259b0473c910de`; **10,641 bytes**.
- Request SHA-256: `b0bee61bb1d6d3ccf339046ee2a0c98ab7cce43bef0adc02d9eed12c92d8a6ae`; Git blob `19b927995e1d7d9cae9caf36c1f18e50cf2c5dad`.
- Artifact `15369384626`: **11,693 bytes**, SHA-256 `5ec75bc048832515c77377f484e95ea67be732839cee9df318c1c7cc3e2e2109`. Root supplied authenticated GitHub observations; this review independently checked the downloaded bytes without a remote call.

All 22 payloads have safe unique paths and valid ZIP CRCs. The original SHA256SUMS completely covers the 21 files other than itself. Archived proof/request bytes equal the frozen local files exactly. The cache-hit setup legitimately omits `elan-init.sh`; the frozen forwarding logger and actual compiler/dependency identities still match.

## Direct inspection of actual checking

The actual lint, reduction build, proof invocation and official checker each returned integer exit code **0**. The checker command is `bash tools/check.sh proofs/oeis-a352632.R1.H1.lean …/evidence/verdict.json`. The official verdict is `accepted` and names `OMA.solution`, the original H1 target, and the correct reduction. The prerequisite is Git blob `f8a26420753fc635e55fd4b6b9b8883dc77386f6`. Checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd` and verifier commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8` retain their accepted hashes.

The actual compiler is Lean **4.33.1**, full commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; all nine package revisions exactly match the frozen environment. The executed proof input is the original source followed by:

```lean
example : _root_.OMA.R_oeis_a352632_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

I reconstructed these complete compiled bytes independently: **10,734 bytes**, SHA-256 `c8dc672a56a8cc5f573c0678cd90613a14902c9dfd4012d05e78b9b1d3289c7f`, agreeing with the actual invocation record. The complete proof log consists of one report:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same sorted axiom set appears in the actual axiom and result JSON. There is no `sorryAx`. The imported parent statement produces the expected `declaration uses sorry` build warning; the finite theorem's actual transitive closure excludes that placeholder.

## Mathematical scope and remaining acceptance

The guarded H1 is exactly: for every natural `n ≤ 200`, if `0 < n`, there exist natural `a,b,c,d` with `0 < a` and `(a+b)(a+2b)+c⁴+2d⁴=n`. The archived proof is the already independently reviewed 200-witness source; zero is vacuous. The separate `n > 200` H2 and unrestricted parent remain open in this review.

The repaired auditor `fab8f2b5f78180c4a677bb427ed5df8ac62522b96af8d0e26cedf89f57619857` also passed on this actual archive, writing only to `a352632_review/actual_artifact_audit/`. Its verdict supplements direct inspection. No Lean process, remote operation, catalog PR check, merge, or CONTROL transition was performed by this reviewer. Owner-controlled publication and exact source-head PR acceptance remain separate gates.
