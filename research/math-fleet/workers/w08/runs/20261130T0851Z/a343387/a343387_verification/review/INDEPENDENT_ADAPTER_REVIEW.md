# Independent review: owned-w08 A343387 verification adapter

**Verdict: PASS for the reviewed adapter/workflow and the concrete source commit S below. No material issue found.** This is a static verification-setup review; the actual official-checker verdict and authenticated artifact inspection remain required. No proposed source was edited, no Lean run was started, and no remote state was changed.

## Reviewed bytes and immutable inputs

| Component | Identity |
|---|---|
| Proposed `verify_request.py` | 5,689 bytes; SHA-256 `98d2593cd7d6e03b5036b803bd1d9391995a308939f6660b5b3e44ff9e618da5` |
| Proposed `math-fleet-w08-a343387-verify.yml` | 7,330 bytes; SHA-256 `90cba0d3bbdda9167a5af0e3b1ff3a7927771ff3fe83c08a0be3a920972231ae` |
| Clean proof source S | `d1ce5feac691bc05027cac9f436f42ef19c527b9` |
| S parent | `b98194d9871d84bad9fa852527a17f431926a410` |
| Exact proof | `proofs/oeis-a343387.R1.H1.lean`; Git blob `898bcb569f63deecf78acc8f0b36d67ced8046d0`; SHA-256 `c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40` |
| Frozen verifier E | Commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8` in the owner repository |
| Official checker C | Commit `e191f84ed55c2358d609a1160837cbc1397e06bd` in the owner repository |

Authenticated same-repository reads independently confirmed S is exactly one commit ahead of the stated parent, adding only the exact proof file. Its bytes match the frozen candidate independently reviewed for all 301 cases. The request/workflow commit W is separate and will be the push-event commit on `research/math-fleet/w08`.

The fetched frozen verifier and lake logger match the adapter constants: respectively `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c` and `5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac`. The three official checker files match the frozen verifier's SHA-256 constants exactly. The reduction at C has the expected Git blob `9563861c5338558bef8a9c225fdb885f276fcfc4`.

## Source S versus workflow W

The adapter checks repository, branch, and push event; the owner checkout must be exactly W. The event must be unforced and undeleted, with `after=W` and `before=W^1`, rejecting a multi-commit push. The request is read from a regular Git blob at W, validated with the frozen duplicate-key-rejecting schema, and copied unchanged into evidence.

The request fixes the owner repository, exact target and canonical proof path, 40-character source commit and Git blob, 64-character proof hash, and every immutable checker/dependency pin. Safe validated outputs drive a separate checkout of S. The frozen prepare function then checks the source checkout head, reads the proof directly from S's Git object, requires mode 100644, verifies both hashes, and stages only those bytes in the checker checkout. The source checkout supplies no executable driver.

The metadata retains all distinct identities. `validation.json` records `source_commit=S`, `owner_workflow_commit=W`, frozen verifier commit E, and the actual owner driver/workflow hashes. The original verifier's `provenance.workflow_commit` is also W because it reads `GITHUB_SHA`; its `verifier_files_sha256` hashes describe the separately checked-out frozen E files. These must not be conflated when reviewing the final artifact.

The adapter is reusable for a later properly reviewed proof request for this same exact target; it does not hardcode one proof hash in executable code. The prepared request was independently inspected: its exact schema, all immutable pins, S, proof blob and SHA-256 match the reviewed values above. Its SHA-256 is `1004622e4eb3070999c4e924346b3fd4a936640478d7e96e87b24650057d2534`; these exact bytes must be published at W. The future artifact audit must bind that exact request to the observed W/run/attempt/artifact. No concrete W or hosted result artifact is claimed by this pre-publication review.

## Runtime and checker integrity

The sole routing override changes the frozen verifier's checker repository to `tharunekam/open-math-agents`; it does not modify its checker commit, expected hashes, request validation, compilation, guard generation, axiom audit or finalization. Checker files are verified before execution and again before acceptance. The exact reduction blob is checked additionally.

The public build input is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the toolchain at Lean 4.33.1. The frozen environment check verifies every dependency's pinned revision and tracked-source cleanliness. Bootstrap script commit and digest are fixed. Cache restore uses an exact compiler/dependency/checker key, with no restore-prefix fallback; cache save occurs before any submitted proof runs.

The inherited frozen verifier checks the Lean release version and records its full version output; it does not separately enforce the compiler Git commit string. The authenticated artifact review should confirm expected compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, as with earlier runs. This review does not assert an environment or result before the actual run.

## Confinement and fail-closed behavior

The final one-line routing correction uses the existing shared `math-fleet-verify` concurrency group, retaining `queue: max` and `cancel-in-progress: false`. Reversing that line reproduces the earlier workflow hash exactly; the wrapper and prepared request are unchanged.

The workflow has a read-only contents token, no persisted checkout credentials, fixed checkout directories, no source-selected execution paths, and pinned action revisions. Request fields cannot inject shell commands: repository and proof path are fixed, the commit is strict hexadecimal, outputs are validated, and subprocess arguments are passed as lists. Shell steps use literal pinned URLs/revisions or quoted environment paths. Anonymous public dependency fetch clears credential-bearing Git settings. The report step prefixes untrusted diagnostic lines with spaces.

The hosted runner begins with a fresh workspace and does not restore the evidence directory. Missing validation, lint, environment, source, actual guard, invocation or axiom evidence makes finalization fault or the gate fail. Accepted evidence requires zero official-checker, import-build and proof exit codes; exact compiled source plus root-qualified guard; unchanged checker files; exactly one complete theorem axiom report; and no unapproved axiom. The frozen gate's documentation-skip outcome is unreachable from this adapter's validation path, which always records `validated` or fails.

Artifact naming binds W and run attempt; internal provenance records S, request identity and run URL. Final acceptance still requires authentic GitHub run/artifact metadata and inspection of that exact artifact. Static source review cannot establish a future hosted verdict.

`AUTHENTIC_SOURCE_BINDINGS.json` preserves the independently retrieved file URLs, exact Git blobs/SHA-256 values, proposed file hashes, and clean source-commit comparison. Python syntax parsing passed. No new optional execution or testing was performed.

