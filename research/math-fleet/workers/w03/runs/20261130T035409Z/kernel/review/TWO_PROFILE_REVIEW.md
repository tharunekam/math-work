# Independent review of the two-profile helper verifier extension

**Verdict: approve the exact frozen extension and MissingOddPrime request for the bounded hosted attempt.** No blocking defect was found. The mathematical source and three original-type guards have separate ordinary-mathematical approval; this review does not claim their compilation has succeeded.

| Artifact | SHA256 |
| --- | --- |
| Runner | `5a4a1371d0f57ca742e47b6f209bf825df527e7d3491f7158a830866739f422f` |
| Workflow | `5210af560eaf4d5cab396e1707452cc9b6dd24f2e10ecb3d69d723820ac30859` |
| Request | `379b1746d4751c1978ebad0b65f8a78fb659799e379f65b90398a7c826c5d3bd` |

The reviewer retrieved the previous executable files from this repository's accepted workflow commit `f99c547dd2893d66310ed9190810052e0ec1f8c8` and verified their hashes against the previously reviewed runner `344024bf...` and workflow `b1f3199d...`. The entire implementation diff and resulting request/profile flow were read.

## Contract confinement

The profile map has exactly two hardcoded helper paths: the existing weighted-divisor helper and `MissingOddPrime.lean` under the same w03 source directory. Each path fixes its guard path, SHA256, Git blob, exact source theorem list, exact named-guard list, and verification-key policy. Unknown paths and mixed combinations are rejected. Requests cannot add a profile, choose an arbitrary namespace, provide a command, or weaken a guard.

The new request selects immutable source commit `8d8470989c0fea25a43a5990db7b29cf81974ad1` in `tharunekam/open-math-agents`, with source SHA256 `f637f16ae16510fc1335eb55c958a6e0c0bc40c86940adeceeccd97e08c83512` and guard SHA256 `605bd1ec50263ebb579f1a6866cb128e01690dc0caa3e9840e73e30977ea7c38`, matching the independent mathematical review.

The raw guard's unique fixed byte identity selects the compilation contract. Preparation reads both source files from their exact committed Git blobs. Immediately before process launch, both helper and guard bytes must also match the validated request. This additional guard check prevents replacement by the other otherwise-valid profile's guard before execution.

## Evidence and compatibility

The MissingOddPrime input preserves the three original raw guard examples and adds three named copies. Its verdict requires all six source/guard axiom reports and the matching guard-provenance list. The previous compiler exit, timeout, version, package, source, generated-input and verifier-file checks remain in place. Full-integrality, nonnegativity and catalog-completion flags remain false for both profiles.

The existing weighted profile retains its policy, verification key, theorem order, generated guard and compiled input. The retained actual request from successful run `46352524179` still produces verification key `8b2e8ff2af7b41d41554d0f7c366530bb446d5a3fd46c46c8f6cca49e6e333a3`, compiled SHA256 `450a61ca54a78201387f06badd736277c37c2faaf0ca4833fcfae743f1a2eb72`, and named-guard SHA256 `10d02fbc4e5e63ea4b77ece397f9bee14ad3d278e7361d331cc720bdd13de54f`. No repeated Lean verification of those unchanged bytes is needed.

The workflow diff only updates the run and step labels for the two supported helpers. Trigger/ref confinement, permissions, pinned actions, public dependencies, environment filter, exact cache key, save-before-proof order, compiler command, time limits and upload destination are unchanged. The source-review requirement and absence of an adversarial-code sandbox remain explicit limitations.

## Focused validation

The author reports 18 passing test methods. The independent reviewer reran the five methods specific to this extension, all passing: accepted weighted identity compatibility; exact MissingOddPrime six-report input; mixed profiles and unknown third profile rejection; swapped guards rejected before `Popen`; and all six reports plus matching guard provenance required. The reviewer read these tests and their synthetic finalization fixtures. No source compilation occurred in the tests.

The prior broader failure gates were not unnecessarily rerun. No implementation edits or remote writes were performed by this reviewer. Approval applies to the exact hashes above; actual MissingOddPrime acceptance remains contingent on the hosted compiler receipt.
