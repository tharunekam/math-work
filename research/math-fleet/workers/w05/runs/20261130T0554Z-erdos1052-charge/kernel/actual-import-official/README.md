# Erdős 1052 H2 official verification

The unchanged official checker accepted `OMA.solution` for the imported H2 statement in 1,460.627 seconds. It checked the root-qualified statement and reported `propext`, `Classical.choice`, and `Quot.sound`. The ten pinned reduction modules compiled successfully in a separate 447.439-second preparation step. [Hosted job](https://github.com/tharunekam/open-math-agents/actions/runs/46386261416/job/141737250562)

| Evidence | Immutable identity |
| --- | --- |
| Accepted proof SHA-256 | `f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b` |
| Proof source commit | `029cea07ef54ee57d186218c9d3fa8e6bcee3062` |
| Workflow and runner commit | `f32e541c8a8eec4a2da73ff72a5a02fb9c98c17e` |
| Dependency reference commit | `7063d4ba1a1921940fc6edf4ea5ff3d2503629d2` |
| Identical checker on fork main | `da3218741bea753c4f0299dbcda039d780d23a24` |
| Checked-in proof Git blob | `07706c0055db00cff06035c0629bf43208ea7637` |
| Uploaded artifact | `15362847159` |
| Artifact archive SHA-256 | `7bea77deb5d284fe68a2e1d6c35c4939a35a2d2d9f17576b11c4f016ef3907f4` |

The proof source, reference inputs and support files were read through `tharunekam/open-math-agents`. `PINS.json` identifies the exact target, four original formal-conjectures inputs, ten reduction sources, checker, linter and catalog data. `EVIDENCE.json` binds the staged proof and records each compiled module hash. `verdict.json` contains the official verdict and the named theorem’s axiom output. `official-compiler-output.log` reproduces its `log` value byte for byte.

The original ZIP contains nine files, including the complete raw import-build log, separate lint and version logs, and the empty checker process log. The checker wrote its result to `verdict.json`. `ZIP-MANIFEST.json` binds each archived member, and `INDEPENDENT-REVIEW.json` records the independent checks.

This receipt verifies the exact intermediate H2 step against the pinned reference. Its `candidate_head` is null. A clean one-proof publishing head, PR, merge and leaderboard credit require separate evidence.
