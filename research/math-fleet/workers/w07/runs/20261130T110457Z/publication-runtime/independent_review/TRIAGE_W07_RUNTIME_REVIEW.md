# Independent review: w07 clean-publication runtime

**PASS — the exact runtime delta is ready for its new head-bound check.** This is static approval, not a compiler verdict or proof publication.

Reviewer: **github_triage**, independent noncontributor to this delta. Only the selected repository was read; no branch, lease, target or PR was changed.

## Exact identities

| Artifact | SHA256 |
|---|---|
| w07 driver, 12709 bytes | `a04e2da603e3c00ef2b2f126c2d9a849f86eff03a029aa90e675d43e84518043` |
| w07 workflow, 7609 bytes | `0a5a9334fc9323444cf6fc535016564bfb41a8697f31a224f90c9ee7093c29f6` |
| Accepted w03 driver baseline | `ce5f55ec366ad18b2d5436c97d2c66efe9624dc1dec923e97f3bbac63224fefe` |
| Accepted w03 workflow baseline | `bd655575f30d0c2c959faaefdff1375a76701928cd2721aba254a5ad71c7e960` |

I independently read [clean source b91192d2a0f46937d7fd362c64c38182b3ade1ad](https://github.com/tharunekam/open-math-agents/commit/b91192d2a0f46937d7fd362c64c38182b3ade1ad). It has exactly one parent, main `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9`, tree `45f9c28bf6ca34cca9cbaf92e65652686260b2bd`, and exactly one added canonical proof, blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. Its proof SHA256 remains `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`.

## Delta and preserved gates

The driver diff contains only the intended fixed branch, paths, source commit, request label, scope labels and description. All executable checks beyond those constants are unchanged from accepted request `2700c76c5ded8e66c39e099b84f487c02fd0311a`, run `46390774112`.

The workflow routes to w07's exact branch and two runtime paths, uses its existing concurrency group and exact cache key, and preserves all action pins, time budgets, read-only permissions and execution order. The runtime demands a nonforced, nondeleted, one-commit push with a single-parent request and no changed paths beyond these two runtime files.

The request checkout is the actual event commit; the proof checkout is the separate fixed clean source. Frozen verifier `e7ef1b98…`, checker `e191f84e…`, parent blob `39c3b791…`, literal H1 guard, 8176-byte proof and 8302-byte compiler input are unchanged. Finalization still requires actual accepted official output, strict integer-zero exits, correct build/proof/checker invocations, exact source/compiled/guard bytes, bound runtime/request/environment evidence, and one complete actual axiom report limited to `propext`, `Classical.choice`, and `Quot.sound`.

All project checkouts use **tharunekam/open-math-agents**. The imported verifier's historical default repository is overridden with the selected repository before operational validation/preparation. Public compilation dependencies remain pinned. No alternate project repository was accessed in this review.

## Credentials, cache and evidence

Checkout credentials are not persisted. Public dependency retrieval is anonymous. Proof execution retains the reviewed environment allowlist and strips credential variables. Actual compiler/dependency checks occur before proof execution; cache saving occurs after those checks and before the proof. The existing w07 workflow used the same pre-proof cache-save order. Exclusive locking remains in place.

The review preserves the prior limitations: environment evidence is pre-proof, and restored/public prebuilt artifacts do not acquire stronger origin attestation merely from this delta. No hostile-code sandbox claim is made.

The author’s four targeted changed-contract checks passed; I inspected the test/result bindings and the actual complete runtime diff. I did not repeat the suite or run Lean.

## New receipt required

The frozen verifier deliberately excludes source commit and request label from its proof-byte verification key. Therefore key `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff` remains unchanged. **That key alone is not evidence that the new clean head was checked.**

The new actual run must bind its request, provenance and immutable source checkout to `b91192d2…`. The earlier `449ed3e…` receipt remains unchanged and separately attributed. At this review, the new request commit had not yet been created, so its actual one-parent/two-file identity remains a publication/readback and runtime gate.

No blocking finding was found. Proceed with these exact two runtime files in the authorized w07 request sequence, and inspect the actual new receipt before canonical proof publication or completion claims.
