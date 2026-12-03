# Recovered Erdős 1 and Green14 sources

The recovered Erdős 1 step passed the unmodified Lean checker. Its exact source and receipts are here. Git accepted the submission branch, and GitHub returned HTTP 502 when opening the upstream PR. [Fork commit](https://github.com/tharunekam/open-math-agents/commit/501636b21c16f9945ffee2a1a0c94deb4b4c238b)

The updated fork batch contains 43 verified Green14 and Erdős files. GitHub returned HTTP 502 when creating the upstream batch PR. [Fork batch](https://github.com/tharunekam/open-math-agents/commit/49710891229ce098e635e1798b7cac80f2424320) · [Submission manifest](manifest.json)

GitHub accepted the fast-forward that added the newly verified proofs to the published batch branch. The manifest records the branch's canonical merge base and the newer upstream commit used to confirm the checker inputs.

The older fork and upstream use different case splits for the same Green14 parent. The earlier reductions match byte-for-byte through that parent. The recovery uses the old split as an alternate R2 reduction of the registered parent and renames its dependents to the corresponding R2 target IDs. Reversing the name changes reproduces all 75 original source files byte-for-byte.

The alternate has 19 reduction sources and 56 proof sources. Every generated hypothesis has a corresponding source, and all 75 passed the current linter. At this checkpoint, 44 files passed the Lean kernel and 31 await kernel checks. Checks of descendants use the exact accepted prerequisite sources in a local test stack. [Green14 manifest](green14/manifest.json)

The older archive readiness record also links four exact targets with earlier upstream submissions and identifies the original prerequisite and compatibility gaps. [Readiness record](older-archive-readiness.json)

## Replay the Green14 proof checks

Use the upstream checkout at the `canonical_comparison_base` in the Green14 manifest. Copy the nineteen archived Green14 reductions into its `reductions/` directory. Copy the desired proof into `proofs/` at the manifest path, then run the upstream `tools/check.sh` with the Formal Conjectures checkout pinned by that upstream catalogue. The manifest identifies the exact source and checker receipt for each file.
