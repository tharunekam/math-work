# Independent source review of the three checker-refresh packets

**PASS for source preparation, exact request identity, and verifier wiring.**
Reviewer: `/root/local_toolchain`. This is not an official kernel-acceptance
receipt and does not review the mathematical bodies of the three large
submitted proofs. No source, packet, submission ref, or shared compiler
output was changed by this review.

The exact machine-readable results are in `FAILED143_PACKET_REVIEW.json`.
The reviewed checker is pinned to
`0e855529584aeb73a12d11028f40aefcec2613b0`; FC remains
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

| Existing PR | Request SHA-256 | Candidate proof SHA-256 |
| --- | --- | --- |
| 176278 | `9abd057b92f9603c356f430b54fc1151bd0c8e682b872db1f5b61d9bd4ae3019` | `2725850c38ac046e689c30cf24a4087b8e614c475b6ea3848703e5eb07109dbf` |
| 176270 | `92001e0f5c9490c210deb3f3a6fb10cae931a467ad7337e5fe0e9d72debd47c3` | `d31835ba8ec77c0bda2e321f36761734c3ebe1c0f254b937d49100c10772e60d` |
| 133246 | `44105fca4bc6ff6665f5ad05736ed4c3fbadee49a15127db0e057a57b375f3d5` | `c7534c3c9b5a3501d56781d7f3b4c62bfde40b4b4ae0252e2ebc74aadd5bbec1` |

All three verifiers are byte-identical to the established template, with
SHA-256 `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4`.
The reviewed workflow hash is
`d24f47b40f3bea6620f31b3e5a58639b374410f904568b48560626e7bf83a19c`.
The packet index hash is
`25a54f5756f92a6d3cd3210cf4c5f550ae6f64cc98f1d2a2c855c1f8b211b52d`;
the manifest hash is
`1d7d5aa1cf48a24f188e0ea7ba8db26e0fbb6ea1ba410cd7a7023c35568bd9d0`.

## Independently checked bindings

- Rehashed all 44 manifest files, including requests, candidate proofs,
  canonical sources, installers, dependency manifests, and raw lint logs.
- Ran the verifier's request-schema and lint-identity validators without
  running its main checking routine or creating bytecode files.
- Confirmed `type: step` for all three leaf proofs. Each has the exact
  `OMA.solution`, target constant, canonical prerequisite, problem ID, and
  import module recorded by the unchanged official lint preflight. The
  packets do not relabel a reduction step as a complete root proof.
- Recomputed Git blob hashes from every archived canonical source and
  matched them to the corresponding paths in the locally available pinned
  Git tree. Confirmed that each candidate proof path is absent at that pin.
- Reconstructed every local OMA import edge from the archived source headers
  and matched the complete prerequisite closure. The two Lonely Runner
  packets each include four canonical sources; the Erdős1 packet includes
  three, with eight distinct required modules overall.
- Scanned all 56,900 canonical reduction/statement source paths at the pin
  and confirmed unique normalized identities for every required module.
- Matched the eleven trusted checker/policy Git blobs to the pin and checked
  all runtime-manifest, nine-package-revision, installer, preflight, and
  publication-source identity links.

A first direct content read caused the partial Git clone to attempt an
unnecessary lazy blob fetch, which returned HTTP 503. The completed review
used `GIT_NO_LAZY_FETCH=1` and verified the archived bytes by recomputing their
Git blob identities against the pinned tree. No network content fetch is
needed for that cryptographic identity check.

## Driver and workflow assessment

The driver checks immutable repository pins, source bytes, canonical module
identity, unmodified checker policy files, dependency revisions, and exact
lint identity before invoking `tools/check.sh`. It preserves the original
verdict and logs. It marks `official_checked` only after exit zero, the exact
official acceptance reason, and one allowed axiom report after the final
nonce marker; failures remain unaccepted. It repeats source, checker, and
runtime checks after execution.

The matrix workflow uses three isolated jobs, the expected immutable
checkouts, read-only repository permissions, no persisted checkout
credentials, and a 90-minute budget accommodating the cache and 3,150-second
checker timeout. The original checker is invoked without modification.
Source/request inputs trigger the workflow; these review files and archived
results do not. Uploads retain logs and checksums even on failure.

No blocking packet or workflow defect was found. Actual hosted acceptance,
current upstream target status, and fresh ownership/source-head checks before
any ref update remain separate obligations. This review does not claim that
those later actions or the official kernel checks have completed.
