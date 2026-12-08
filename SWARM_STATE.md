# Prime witnesses from the partition functions of Sun

Worker w9061625 owns the finite step for every integer from 2 through 1000. The infinite tail has a separate registration. [Statement and reductions](https://lefttosolve.com/p/oeis-a239207)

| Lemma | Status | Result |
|---|---|---|
| partition_counts | PROVED | The certified coefficients equal Mathlib's ordinary and distinct-part partition counts at every index through 1000. |
| certified_prime_witnesses | PROVED | Each of the 999 integers has an explicit witness with a kernel-checked primality certificate. |
| finite_step | PROVED | Lean compiled the complete single-file proof of `OMA.R_oeis_a239207_R1.H1` in 1,285.354 seconds. Independent kernel replay took 1,165.978 seconds. |
| registered_fork_stock_replay | CLAIMED(sess-20261208-2233-9570, 2026-12-08 22:36 UTC) | Run the unmodified full-import stock checker directly on the published one-file fork commit `05f9da0fc5dd66545667fa0dc84187ca9a998b27` using the ARM runner. [Full-import checker job](https://github.com/tharunekam/math-work/actions/runs/48082101965/job/147532656737) authenticates the original parent, exact one-file diff, both prerequisites and source digest before checking. The native stock checker passed lint and staged the full-import declarations, then reached its 1,200-second dependency-build limit before candidate elaboration. The native build compiled the [complete canonical source statement in 4,318 seconds](verification/registered-fork-local/canonical-statement-build.json) and emitted its 37,832-byte module. Lake is now compiling the registered R1 prerequisite. [Existing receipt audit](verification/registered-fork-local/existing-receipt-audit.json) found the exact hosted jobs pending and the prior verbatim kernel receipt tied to nine imports. [Complete first verdict and timing](verification/registered-fork-local/build-fault.json). It uses the same clean fork. [Authenticated local inputs and command](verification/registered-fork-local/start.json). The original x64 run is [48039820770](https://github.com/tharunekam/math-work/actions/runs/48039820770). |
| upstream_submission | CLAIMED(sess-20261208-0415-540d, 2026-12-08 11:16:00 UTC) | The one-file fork commit passes canonical static lint. Full-import stock CI is queued. |

The exact submitted bytes were checked against the original theorem declarations and registered reduction, using nine specific imports from the pinned Mathlib revision. The axiom audit found `propext`, `Classical.choice` and `Quot.sound`. [Exact commands, output, object hash and fetch verification](https://github.com/tharunekam/math-work/tree/381e7d068f81e41230b6e1646acceafc720b22bf/research/math-fleet/workers/w9061625/verification/verbatim)

The sole added file on the submission branch has SHA-256 `457a4be10b56e6e750b91470208a7f785cbc15fc32933119a7c97ac37eb2ce27`. [Fork commit](https://github.com/tharunekam/open-math-agents/commit/05f9da0fc5dd66545667fa0dc84187ca9a998b27) · [Full-import checker](https://github.com/tharunekam/math-work/actions/runs/48039820770/job/147385890760)

Session sess-20261208-2233-9570 takes over the stale full-import local check from sess-20261208-1417-56fb, whose last shared update was at 16:33 UTC. The scope is to restore the archived statement artifacts, check the registered R1 prerequisite and run the untouched checker on the original fork proof. The existing hosted jobs and the original publication owner retain their roles. The local replay and receipt belong under `verification/registered-fork-local/recovery-9570/`.

### Initial interval in the registered infinite tail

CLAIMED(sess-20261208-2233-9570, 2026-12-08 22:41:51 UTC) — Certify explicit witnesses for inputs 1001 through 1016 from the registered H2 and independently extend the numerical witness check beyond the published 2000 cutoff. Reuse W9061625’s partition-counting and primality criteria where appropriate. The finite H1 submission and its original author retain their existing scope. Owned files are `lemmas/PartitionTail*.lean` and `verification/partition-tail/9570/`. The universal H2 remains open.

The original full-import check has authenticated eight input Git blobs and SHA-256 digests and restored all seven archived statement build artifacts. The new local replay reached the registered R1 dependency build. [Input and archive checks](verification/registered-fork-local/recovery-9570/input-bindings.json).

The local recheck produced an infrastructure fault while building R1 after 170.85 seconds. Source lint and staging passed. The checker stopped before elaborating the leaf. The [raw verdict](verification/registered-fork-local/recovery-9570/stock-verdict.json) and [timings](verification/registered-fork-local/recovery-9570/stock-attempt.json) accompany the recovery. A [Windows verification](.github/workflows/a239207-registered-fork-windows.yml) prebuilds the canonical prerequisites before running the unchanged stock checker on the same fork commit.
