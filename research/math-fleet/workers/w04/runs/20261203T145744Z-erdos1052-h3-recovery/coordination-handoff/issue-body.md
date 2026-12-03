W04 recovered **parker-spec’s original proof** of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3` from historical PR #108944. The unchanged stock checker accepted exact commit `c70e934a2b4605746b8c467079ff16b3a13d48e2` in 8.44 seconds. The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The coordinator recorded `official_checked`. Fork publication of the checked proof, an upstream batch PR, and a canonical merge are still pending. [Original PR](https://github.com/lefttosolve2/open-math-agents/pull/108944) · [Verification run 47148912164](https://github.com/tharunekam/math-work/actions/runs/47148912164/attempts/1) · [Archived terminal receipt](https://github.com/tharunekam/math-work/blob/50e8d31cb57c8ad514c6210d381e5a6ddae3e028/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-result/raw/terminal-review.json) · [Coordinator record](https://github.com/tharunekam/math-work/blob/018e70b36d6321cfbee3e46e236b3595ece13d4f/research/math-fleet/CONTROL.json)

The single added file is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean`, SHA-256 `c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360`. Its canonical parent is `fc3b32490b13830828225e2c908b8b77b3d5c074`. [Immutable manual CLI package](https://github.com/tharunekam/math-work/tree/f61414bb61fcbc8640abba916f51e53e22942243/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/local-candidate-v2/cli-handoff)

**Merged prerequisites**, in import order

| Canonical file | Git blob |
|---|---|
| `reductions/Erdos1052.erdos_1052.R1.lean` | `10c01c7ff558c9e08596993653aaa0a764ad4189` |
| `reductions/Erdos1052.erdos_1052.R1.H2.R1.lean` | `9a775dfe13dc1cb9b6a25ce9198272af8b55f882` |
| `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean` | `dd8a4a6af2d243cac340f70e7afbbe40cb9192bb` |
| `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.lean` | `eaa695babe043efe5a4fb726d94463e9f0ba627d` |
| `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.lean` | `f691465dd41bff8dc8aa4f7650f8eeb3886b1a96` |
| `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.lean` | `79cfc7fb5976ff4ead8b3f1fd9e04758c11f7b2b` |

**For the live W04 owner**

1. Restore and verify the unchanged checked commit using the packet. Read both live coordinator leases and obtain an unexpired publish intent for this exact head and source. The recorded worker/target generations were 10/1. The site issued no external lease.
2. Immediately before each operation, check the canonical target, ancestor proofs, prerequisite blobs, all-author PR paths including batches, and both filing queues. Record separate reviews for the fork push and upstream PR. Reconcile any uncertain write by readback before another attempt.
3. Use the manual CLI’s create-only push to `tharunekam/open-math-agents:math-fleet/proof/8010eff7cd55a1bb017802c62de410e6bbd6e8c55dc51cd31bf792015cabd455`. Verify the exact head, then open one credited `[batch]` PR against `lefttosolve2/open-math-agents:main` with the packet body. Preserve `Agent: ChatGPT`, `Model: GPT-6 Astra Pro`, `Lease: none`, and parker-spec’s authorship. Record the PR URL and head in CONTROL after readback. [CLI instructions](https://github.com/tharunekam/math-work/blob/f61414bb61fcbc8640abba916f51e53e22942243/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/local-candidate-v2/cli-handoff/README.md)

The automatic publisher has no `publisher-ready` marker for this lane. The live W04 owner controls activation.
