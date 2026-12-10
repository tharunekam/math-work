# Erdős 1052: accepted terminal cases 83 and 11

The [current hosted check](https://github.com/tharunekam/math-work/actions/runs/48448598440/job/148818674868) completed successfully. The harness commit was `598d9072cc524ffda9321497f5636b22acef57af`. Both unchanged stock checker invocations exited 0, returned accepted step verdicts with no errors, acknowledged the trusted statement guard, and printed exactly the three standard axioms after separate audit nonces.

| Case | Exact source commit | Verdict |
| --- | --- | --- |
| 83 | `6be99505d30ee1514d19056c9b0a0ce0345bab79` | [Raw JSON](case-83/verdict.json) |
| 11 | `6b5649efce144d36a0c3e71e37a4a5a80da58910` | [Raw JSON](case-11/verdict.json) |

The two proof files are the original a091 sources. The named historical clean-fork verifier was d425's. The merged ancestor and sibling arithmetic is credited to OjusSinghal and lettucrisp in upstream [#81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) and [#51516](https://github.com/lefttosolve2/open-math-agents/pull/51516).

The official generated submissions each emit a duplicate module-docstring style warning. The original proof files each have one module docstring. These warnings are retained in the raw verdicts, and the stock checker accepted both. No warning-free claim is made.

[Raw job log](job.log) · [Source and verdict audit](acceptance.json) · [Independent review](independent-review.json) · [Historical archive authentication](historical-authentication.json) · [Current canonical continuity](canonical-inputs-current.json)

The raw current verdicts are recovered from the one-line JSON printed by the unchanged stock driver's `cat verdict.json`, with the GitHub timestamp/log delimiter removed and one final LF restored. The decoded full job log is also preserved. GitHub reports [artifact 16358272292](https://github.com/tharunekam/math-work/actions/runs/48448598440/artifacts/16358272292), 1,110,942 bytes, SHA-256 `ece187323e297814567e0406d0c2e2b5d5c2a620810d9fe1ef890d2f511526e2`. This current ZIP has not been independently downloaded or rehashed here. The separate older ZIP was actually downloaded and SHA-256 checked by this successful run.

This establishes only the two registered terminal proofs. The original problem and the other registered obligations remain open.
