# Independent actual clean-head receipt review

**PASS.** The actual native run [46409463567](https://github.com/tharunekam/open-math-agents/actions/runs/46409463567), job `141816266365`, accepts the named target at clean source `b91192d2a0f46937d7fd362c64c38182b3ade1ad`. This review independently checks the downloaded evidence; it does not compile or download the proof again.

## Exact head and archive binding

The actual request and provenance bind request/workflow commit `8c4756b192fb9632ec9657a249bdf158d7caedd7` to the clean source above. Independent same-repository commit readback confirms that the request has the single parent `3cf1f08e444c2da2be9bbc6d61d7cdc12556ee95` and exactly the two reviewed runtime paths. The separately captured clean-source readback confirms one added canonical proof above main `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9`.

Artifact `15377815483` has a 28,850-byte ZIP with SHA256 `e835960c05b9bfe43bfcbe5def1c9740b9af5c5e85f1c40bcf06e794c0f804c0`, equal to the API digest. All 27 archive members match the extracted bytes. All 26 entries of `SHA256SUMS` match and cover every other file. The archive has no duplicate, traversal or symlink members.

The 8,176-byte source has SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a` and Git blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. The 8,302-byte compiled input has SHA256 `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d`. It is exactly this source plus the original 98-byte target guard and the axiom-print command. The guard SHA256 is `1cb01dc559228acd0a466e649300211d4599e50c8e439696f0fbcb606658e8de`.

The verification key `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff` intentionally excludes source commit and request ID. Its equality to the older accepted key is expected and is **not** the new-head evidence. The actual new request, provenance, checkout records and native invocations provide that binding.

## Actual checks and environment

The lint, official checker, parent build and proof invocation each record a strict integer exit code of zero. Their arguments, working directories, single-thread setting and ordered timestamps match the reviewed contract. The parent build completed 8,992 jobs in 280.285011 seconds; the proof invocation took 3.392071 seconds. All 22 job steps succeeded. The official verdict is `accepted`, and the helper result is `kernel_checked`.

The actual proof log has exactly the three permitted axioms, `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. Its only proof warning is `unnecessarySeqFocus`. The original literal guard checks `OMA.solution` against the registered `R47.H1` type; no statement weakening or substitute guard is used.

The actual Lean version is 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Lake is `5.0.0-src+819816b`. All nine dependency revisions and the complete manifest hash match the accepted pinned environment. Checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`, registered parent blob `39c3b79102e2499a996e5e54c6b69e6782e95088`, checker/verifier hashes, and the new reviewed workflow/driver hashes also match. The machine-readable review records all pins.

One observed environment difference is explicit: this run used Elan 4.5.0, while the prior source449 receipt used 4.4.0. The frozen contract pins the installer bytes and Lean toolchain, not the old manager release. The installer bytes, Lean, Lake and all package revisions match, so the difference is not a violated gate. The environment report is pre-proof evidence; no post-proof dependency audit is claimed. The existing limitation concerning the origin of prebuilt dependency/cache artifacts remains. The recorded proof environment contains no forwarded credentials.

## Scope and recommendation

There is no receipt blocker. The owner may continue the already-authorized canonical publication process using the exact clean source and this authentic new-head evidence. The precise accepted target is `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`.

This review does not complete the parent or full Erdős problem, establish novelty, create a canonical PR, or assert upstream/catalog acceptance. The old failed owner run and the accepted source449 run remain separate historical records. No remote mutation, new native run or duplicate artifact download was performed by this reviewer.

Reproducible local checks and the complete artifact inventory are in `TRIAGE_VERIFY_NATIVE_RECEIPT.py` and `TRIAGE_NATIVE_RECEIPT_CHECK_RESULT.json`. This review is independent of the candidate proof repair and the w07 runtime adaptation.
