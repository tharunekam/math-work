# Independent actual native replay receipt review

**PASS — the exact repaired replay substep was accepted by the unchanged pinned official checker.** This conclusion is based on the downloaded artifact, actual invocation exits and axiom report, together with the previously reviewed fixed runner. It is not inferred from the green workflow badge alone.

## Exact execution

- Repository: `tharunekam/open-math-agents`.
- [Run 46390774112](https://github.com/tharunekam/open-math-agents/actions/runs/46390774112), attempt 1, job `141752376402`.
- Request/workflow commit: `2700c76c5ded8e66c39e099b84f487c02fd0311a`.
- Immutable proof-source commit: `449ed3ebf58eaf5707718023031939a2887cfb79`.
- Artifact: `15364871314`, 28,028 bytes, SHA256 `bcbb3bac6c90222950ed2dcd7b29eaa4e2cb969cc7c83153a2281aec97f28fdc`.
- Verification key: `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff`.

The ZIP digest matches GitHub metadata. All 27 archive members match the extracted files, and all 26 non-self entries in `SHA256SUMS` pass. The archive and original failed-run archive remain preserved.

## Source, target and native result

The 8,176-byte source is byte-identical to the independently reviewed four-expression repair: SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`, Git blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. The 8,302-byte compiler input is exactly this source followed by the original 98-byte root-qualified target guard and `#print axioms OMA.solution`; its SHA256 is `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d`. No statement, import, registered target or guard was substituted.

The guard checks `OMA.solution` at the exact registered `R47.H1` replay target. The unchanged official checker reports `accepted`; the helper reports `kernel_checked`. Lint, registered-parent build, proof and checker exit codes are all integer zero. Recorded arguments, working directory, one-thread setting and compiled bytes match the intended execution. The build took 407.926055 seconds and the proof took 5.179416 seconds, within their fixed budgets.

The actual proof log contains exactly one `OMA.solution` axiom report, listing only `propext`, `Classical.choice` and `Quot.sound`. This agrees with `axioms.json`, the official result and helper result. There is no error or `sorryAx`; the only diagnostic is an unnecessary-sequence-focus linter warning.

## Pins and execution boundary

The actual receipt binds the unchanged official checker at `e191f84ed55c2358d609a1160837cbc1397e06bd`, the frozen verifier at `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, registered parent blob `39c3b79102e2499a996e5e54c6b69e6782e95088`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the exact nine package revisions. Actual Lean is 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Checker and observer hashes match the frozen reviewed inputs.

The request changes exactly the two allowed w03 runtime paths. Its workflow and driver hashes match the frozen local files. The successful preflight enforces the registered parent blob before compilation; this reviewer did not freshly retrieve the parent text after rate limiting. The cache save occurred before the recorded parent build and proof. The checker receives the reviewed environment whitelist with no credential environment forwarded.

The dependency environment is measured **before proof execution**. No post-proof package audit or independent provenance attestation of reused prebuilt artifacts is claimed. The frozen verifier workflow hash in provenance identifies the common verifier input; the separate `validation.json` workflow hash identifies this actual w03 request workflow.

## Scope and preserved failure

This is native acceptance of the exact replay substep against its original registered target. It is not a claim that the whole parent problem or catalog target has been completed, that an upstream submission was accepted, or that a new mathematical theorem was discovered. The review performs no remote mutation, owner-lease action, PR creation or compiler rerun.

The original failed run `46382073872` remains separately preserved, including ZIP SHA256 `d3f9710ea839260168f92285b72eed4393ab26775bf883c6a2a2169cdaf4b987`; the accepted receipt does not overwrite or relabel that failure.

Reviewed independently by `github_triage`, who did not author this repair or runner. The accompanying JSON records exact machine-readable bindings and all scoped limitations.
