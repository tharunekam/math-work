# Independent review of the isolated w03 replay runner

**PASS for one hosted check of the frozen candidate. Native proof acceptance remains pending.** No code change is requested.

The exact reviewed runtime is:

| File | SHA256 |
| --- | --- |
| `math-fleet-w03-erdos1052-replay-helper.yml` | `bd655575f30d0c2c959faaefdff1375a76701928cd2721aba254a5ad71c7e960` |
| `verify_erdos1052_replay_helper.py` | `ce5f55ec366ad18b2d5436c97d2c66efe9624dc1dec923e97f3bbac63224fefe` |

The source checkout is fixed to `449ed3ebf58eaf5707718023031939a2887cfb79`, with the independently reviewed 8,176-byte source SHA `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`. The request checkout instead uses its actual later `github.sha`. The driver validates a single-parent, non-forced push whose only changed paths are a nonempty subset of these two runtime files. Source, evidence and STATE changes cannot be bundled into that request.

## What was verified

- The workflow is push-only on w03 with read-only repository permissions and no credential persistence. All project checkouts are the authorized repository; the distinct public mathematical compilation dependencies remain explicitly pinned.
- The unchanged common verifier is pinned at `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`; its bytes, runtime lock and local observer were inspected. The exact official checker script was inspected at its expected SHA. The in-memory checker-repository override changes routing, not checker code or proof rules.
- The registered parent comes from checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`, with mandatory blob `39c3b79102e2499a996e5e54c6b69e6782e95088`. It is never taken from the candidate source tree. Fresh parent-text reads returned429; this pin is grounded in root's prior immutable tree/metadata observation. The runtime verifies it before preparation/build. This review does not claim an independent parent-text reread.
- The original root-qualified target guard and audit suffix are preserved exactly. Independently reconstructed compiler input: 8,302 bytes, SHA `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d`. Verification key: `1ed89aae2f74b8c765c83370e0bbd07a95214b64f54ff383a5139abc181d9dff`.
- Preparation executes Git identity checks and official Python lint, not the proof. Cache save follows actual compiler/full-manifest/package validation and precedes proof execution; there is no later save. The proof/checker subprocess receives a short environment allowlist without GitHub/Actions credentials, `LEAN_PATH`, or inherited user Git configuration.
- The exclusive lock, fixed import/proof timeouts and workflow budgets align. Final acceptance requires the unchanged official accepted verdict plus exact source, compiler input and guard; strict integer zero checker/build/proof exits; correct command, working directory, threads and compiled hash; a single complete `OMA.solution` report using only allowed axioms; and unchanged bound request/runtime evidence. Missing, altered, timed-out or forbidden evidence cannot become a `kernel_checked` helper result.

I inspected the13-method synthetic harness and its hash-bound passing receipt. I did not rerun optional tests, execute Lean, change an author file or perform a remote mutation. The complete frozen nine-file manifest and source/runtime/guard identities were checked locally.

## Limits and publication condition

This is complementary w03 verification of the exact repair. It makes no owner-lease, normal PR, parent-target completion or upstream-acceptance claim. Prebuilt dependency artifacts are reused; their origin is not independently attested by this packet. The job is scoped to the reviewed source and is not an adversarial-code sandbox.

Recheck w07 head and latest replay immediately before publishing the one two-file request. An actual replacement by the owner takes precedence over duplicate execution. After the hosted run, independently bind the downloaded artifact, native exits, exact compiler input and clean axiom report before reporting success.
