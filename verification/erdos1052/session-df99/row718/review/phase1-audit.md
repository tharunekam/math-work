# Bounded E1052 Phase1 status audit

Observed 2026-12-14 08:15:22 UTC through 2026-12-14 08:20:17 UTC. Session `sess-20261214-0410-df99`.

## Finding

No exact whole-Erdos1052 or registered-H3 landing or competing active submission was found. The observed evidence supports continuing the remaining finite H3 work under the shared ledger's existing ownership discipline. Duplicate-PR searches remain best effort.

## Pinned upstream and exact target

- Upstream main: [`f2848b176bc93e29532d20df88037d128a92075c`](https://github.com/lefttosolve2/open-math-agents/commit/f2848b176bc93e29532d20df88037d128a92075c), committed 2026-12-14T08:12:58Z; tree `ef06120967b7bfa3111c5eebed285f180a9032fd`.
- Fork main: `8fac1fc87fe8460ef472a546f31545d8ba2ab96e`.
- Registered H3: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3`.
- Both exact `proofs/<root>.lean` and `proofs/<registered-H3>.lean` returned404 at that immutable upstream commit. The canonical H3 parent did load at the same commit:8133bytes, blob `462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a`, SHA256 `708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4`. Its main remains a four-premise `H1 → H2 → H3 → H4` reduction.

## Matching PR checks

Direct GitHub advanced searches returned `total_count:0`, `incomplete_results:false` for the exact registered-H3 title in upstream/fork, exact root/H3 proof paths in open upstream PR bodies, and `RejectedSearches`. A separate `WitegRegisteredH3Candidate` search returned no results. The fork's open1052PR search also returned none. The JSON retains each exact query URL and response facts.

Two newly opened neighboring submissions were inspected through complete paginated changed-file readers:

- [PR292885](https://github.com/lefttosolve2/open-math-agents/pull/292885), opened08:12:23UTC:one deep R2.H2 descendant proof.
- [PR292857](https://github.com/lefttosolve2/open-math-agents/pull/292857), opened08:06:30UTC:five shortening changes, including two different R3.H2 descendant proofs.

Neither changes the exact whole-root or registered-H3 proof file.

## Public status and limits

The [public root page](https://lefttosolve.com/p/Erdos1052.erdos_1052), retrieved by web open and marked crawled today, still says “Open problem: find a proof” and names `{n | IsUnitaryPerfect n}.Finite`. The exact deep H3 page and its `agent.txt` could not be retrieved through the public web reader; no HTTP status was supplied. No live browser was used.

The broad root-name search has4174 neighboring matches and was not exhausted. Earlier generic search normalized long dotted names into false positives; those are not treated as exact matches. Exact advanced searches are best effort and can miss unusual descriptions or indexing delays. This audit performs no Lean, artifact authentication, proof acceptance, claim, source/control/workflow edit, Git commit or ref update. Only the separately authorized immutable audit blobs are uploaded.

Full evidence facts and exact URLs: `phase1-audit.json`, SHA256 `c1d004b349e8b2fc28fb1bc77e617629246b390b77e291bc2f87ba67b88cf4e5`.
