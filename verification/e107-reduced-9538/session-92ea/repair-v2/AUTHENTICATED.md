# Authenticated results and implications

## Conditional reduction — previous run 48442766861

[Job 148798498497](https://github.com/tharunekam/math-work/actions/runs/48442766861/job/148798498497) produced artifact 16355273965. The complete [original GitHub ZIP](group0-original.zip) has 7,003 bytes and SHA256 db7cfc61b2698828e95a82872b710b9aa3821d3582cfa9216b39a430a4005859. The [independent artifact audit](group0-artifact-audit.json) verifies the archive, all three command logs, target, theorem, source SHA256 and exactly one named axiom report.

The unchanged 404,995-byte reducer was **accepted** by the canonical checker and compiled natively. The exact final axioms were Classical.choice, Quot.sound, and propext. The standalone replay then failed on import resolution, exit 1. The corrected five-job run 48451343753 is separate. The accepted implication requires all four hypotheses; it is not a proof of registered H2.

## Isolated case zero — run 48453253252

[Job 148834548107](https://github.com/tharunekam/math-work/actions/runs/48453253252/job/148834548107) executed the pinned diagnostic on the exact Init-only projection. [Authenticated receipt and raw compiler error](singleton-zero-artifact-audit.json). GitHub ZIP 16358478072 had 2,242,008 bytes and SHA256 123c0028777e5e44b460623dd5289308f304a11dd712cf4723772e7ee044ceb5. Its digest, exact script and workflow Git blobs, both staged source hashes, core object and all four command-log hashes were independently checked.

| Phase | Exit | Seconds | Peak RSS, KiB |
| --- | ---: | ---: | ---: |
| Core compiler | 0 | 3.204 | 659,992 |
| Core kernel replay | 0 | 0.301 | 464,104 |
| Case 0 compiler | 1 | 48.569 | 6,145,340 |

The kernel reported excessive memory consumption during the decision tactic. The generated error-recovery axiom report included sorryAx. There was no singleton object, no independent singleton replay and no verified finite theorem. This failure is explicit; by contrast, the earlier local range SIGKILL had no conclusive diagnostic.

## Exact input profile

[Source profile](trace-profile.json), [reproduction script](classify_traces.py). The JS and Python reconstructions agreed; Python verifies the exact Git and SHA256 binding and runs the seven-round lookup for each compact case. The split and compact indices are disjoint. All 990 cases and 31 original blocks are accounted for.

| Half-open interval | Compact | Split | Reconstructed |
| --- | ---: | ---: | ---: |
| [0, 256) | 29 | 20 | 207 |
| [256, 512) | 20 | 6 | 230 |
| [512, 768) | 20 | 10 | 226 |
| [768, 990) | 32 | 6 | 184 |
| Total | 101 | 42 | 847 |

Case 0 has a single compact resolution step with 12 parent references. No fallback reconstruction is involved. Direct kernel decision already exceeds the diagnostic memory cap for this singleton, so smaller windows alone do not fix the observed problem. This is not an impossibility result at other memory limits. It motivates a proved decomposition of the original one-step checker and its database accesses before attempting wider blocks. Case 10 is the first reconstruction case. [Trace-cache analysis](../native/TRACE-CACHE.md) concerns a different cost and supplies no claimed speedup or proof.

The [read-only E1191 audit](../audit/erdos1191-pr234766-readonly.json) is separate. It identified no actionable PR repair, confirmed the existing head and receipts, and did not claim fresh queue clearance.
