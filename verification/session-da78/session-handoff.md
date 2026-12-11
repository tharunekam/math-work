# Session handoff — sess-20261211-2011-da78

Checkpoint: 2026-12-11, approximately 21:30 UTC. All work claimed by this session is complete or released. Existing authorship, other sessions' work, and filing priority are preserved.

## Exact result delivered

[Upstream PR #259847](https://github.com/lefttosolve2/open-math-agents/pull/259847), **[batch] Erdős 64: classify order-35 incidence structures**, was opened by `tharunekam` at 21:19:13 UTC. It adds only:

```text
proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean
```

The registered theorem is exactly `OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2`. This is one classification step in the reduction tree. The full Erdős 64 conjecture is not claimed solved.

The final read at **21:29:01 UTC** showed the PR open, unmerged, mergeable, and still at the exact verified head. The five-minute follow-up ending at 21:25:19 UTC found no batch verdict, comments, reviews, requested changes, or actionable failure. Ordinary `check-proof` run 48877978873 is deliberately skipped for the batch route. That skip is neither a fresh theorem acceptance nor a compiler failure. This account cannot merge directly into upstream; its existing batch processing or maintainers must perform the merge.

### Exact verification and submission binding

| Item | Binding |
| --- | --- |
| Fresh full stock run | [48873045373](https://github.com/tharunekam/math-work/actions/runs/48873045373), job 150294356616 |
| Actual verdict | `accepted`, exit 0; exact statement guard passed |
| Axioms | Exactly `propext`, `Classical.choice`, `Quot.sound` |
| Canonical tested base | `cf132ca7359511e05abdd684e74c885cb2feacce` |
| Tested commit | `243b30388c106a429247d862fbc0eca803980d00` |
| Submitted commit | `2e6577488179bb2a87897d6e31778b459a668bc3` |
| Identical tested/submitted tree | `0fcfd6ed3fcf6efc300e33584afc4051b2fc5cd8` |
| Proof bytes / Git blob | 468,138 / `7a261d6330376b6a5b3811696a749cf617b3c49f` |
| Proof SHA-256 | `943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2` |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The unchanged stock check took 1,158.03 seconds, including 994.23 seconds in the candidate phase. Eleven nonfatal module-docstring style warnings are preserved. The full original ZIP, all 18 raw members, tested clean Git bundle, proof bytes, exact command, verdict, axiom report, and independent authentication are durable at [acceptance commit db6b42d](https://github.com/tharunekam/math-work/tree/db6b42dcc9b76358e9368b41a716a53c8dcf6ceb/verification/session-da78/hosted-accepted). Remote readback verified all 35 files in that archive's digest manifest.

Two earlier full stock acceptances, runs 48471611154 and 48471516465, were recovered from stale pending records. They accept the same proof bytes. The fresh acceptance was checked against a clean one-file tree, and all 20 relevant catalog, checker, workflow, and ancestor inputs remained identical at the later canonical snapshot `bc30e5da7ae7d01db1db3fef914497d4dc714e9d`.

The proof classifies the distant five-clique case through a Petersen-cover argument. Its complementary case reduces to 174 paired-tree starts and uses kernel-checked certificate replay. A separate finite computational review extracted all three literal models from the registered statement, verified their structural premises, constructed the required normalization permutations, and checked the conclusion's orientation. That review is supplemental nonvacuity evidence, not a substitute for the universal Lean theorem. Its code and exact inputs are under `model-review/`.

Mathematical and implementation credit remains with W878, `sess-20261210-0059-a615`, and the contributors credited in the unchanged source, including animeinc, lozeio, and Sean McLellan/Oceanswave.

### Publication route and ownership

The fork head was pushed and fetched back before filing. The GitHub integration returned HTTP 403 for upstream PR creation; an exact-head all-state PR lookup still returned no PR. The authorized connected Brave session created this one PR after a successful live signed-queue check at 21:18:49 UTC. No duplicate signed receipt or automatic-publisher intake entry was created.

The published PR body, exact changed-file list, remote-head binding, priority observations, connector rejection and browser resolution are preserved in [publication checkpoint 85f6fba](https://github.com/tharunekam/math-work/tree/85f6fbaef15659d6d703479312e23d090072d0cf/verification/session-da78/publication). The E64 ledger is `SUBMITTED`; the publication claim is released. Follow **the existing PR #259847** for its batch verdict or canonical merge.

The earlier local fresh stock attempt was killed with exit 137 and returned rejected. Its empty candidate log and actual failed receipt remain in `local-stock-rejected/`. The hosted acceptance resolved the gate without source or checker changes. Do not relabel the local failure as an acceptance or rerun it unchanged without a concrete resource change. Restoring genuine dependency cache files was necessary after an earlier cleanup invalidated Lake facets; generated dependency C files are not disposable cache downloads.

## Other completed, committed work

| Scope | Exact completion | Durable checkpoint |
| --- | --- | --- |
| arXiv 2609.07551 receipt reconciliation | Confirmed all six original receipts 64505–64510 landed with matching canonical blobs. Identified the already-filed A receipt 80056 and preserved its priority. Root problem remains in progress. | [935c532](https://github.com/tharunekam/math-work/tree/935c532a01f6e94d8b8a56006827c3e45843fb3a/verification/session-da78/arxiv-receipts) |
| OEIS A247824 stock reconciliation | Authenticated the existing clean-fork stock acceptance of the split reduction and both slope-18/19 leaves; all 23 original artifact members and source digests match. Original signed receipts 69478–69480 remain the submission route. | [4db3503](https://github.com/tharunekam/math-work/tree/4db350377f756ad9bbbf6f2c501860ea41da3562/verification/session-da78/a247824-stock) |
| Erdős 107 support component | Authenticated the 146-case `E107Copy91.Refuted` support contract: 56 original inputs, 58 object hashes, 119 successful commands and the independent kernel replay. This is a component proof, not the full registered H2. | [a4e6384](https://github.com/tharunekam/math-work/tree/a4e6384d3461e2cd555f604d66e0dd7f3b377bf8/verification/e107-reduced-9538/session-da78/support146-reconciliation) |
| Erdős 1052 physical application | Authenticated Level18Physical: 38 raw members, 15 input modules, 18 successful commands, five named axiom audits and the 1,651.1-second kernel replay. Under the exact registered assumptions, the pure/triple residual cofactor is greater than 5000. | [33f86d5](https://github.com/tharunekam/math-work/tree/33f86d57ef592d5de150d5825d96e66a034a2016/verification/erdos1052/session-da78/level18-physical) |
| Erdős 1052 conditional H3 linkage | Authenticated all six phase archives, all 657 actual source/object pairs, 657 strict builds, 657 independent kernel replays and the final audit: 1,315 successful commands. The linkage still assumes 783 ordinary and 72 six-hole tests. | [33f86d5](https://github.com/tharunekam/math-work/tree/33f86d57ef592d5de150d5825d96e66a034a2016/verification/erdos1052/session-da78/h3-linked) |
| Erdős 1052 conditional Mathlib prefix | Reproduced the exact three-source derivative and authenticated its compiler and independent kernel success, five standard-axiom reports, all 13 warnings, actual 14 MB object and original native setup. The omitted final theorem and both Boolean computations remain unevaluated. | [72810b7](https://github.com/tharunekam/math-work/tree/72810b73c2152aac1614a7cb6000d8fb03b856b8/verification/erdos1052/session-da78/h3-prefix) |

These were exact existing-work completions and receipt reconciliations. No new mathematical authorship is claimed for inherited proofs. No conditional component was submitted as a solution to its complete registered parent.

## Current restart conditions

1. **E64:** Follow PR #259847. Mark `MERGED` only after an actual merge and matching canonical proof blob. If a concrete checker failure or conflict appears, claim its repair and update this PR; do not create another filing. The old mask/Hall claims are superseded by the accepted two-tree route.
2. **arXiv A:** Receipt 80056 was still queued at 21:23:42 UTC and absent from canonical `e835e266fc82ada5bcbdbb93bc94d1196a792aba`. The live ledger at `d902f599d527dd840dc3be3e90a4c1c740e22496` records session-3823's A scope completed/released after discovering this existing receipt. The B-plus-axial-leaf continuation remains blocked until A's exact blob `4be7256b0682cdaeefbea0d88b8a2f8d428781d6` lands. Refresh current ownership and filing order then.
3. **A247824:** Receipts 69478–69480 were all queued at 21:23:40 UTC, with all three exact paths absent from that canonical snapshot. Follow the original envelope `c68ec99be93ef009c217c1ae`; the original scheduled publisher retains filing responsibility.
4. **E1052:** Reuse the authenticated physical, linkage and prefix components. The 783 ordinary and 72 six-hole tests, full H3, uniform bounds and root remain open. The prefix diagnostic deliberately omitted a 286-byte tail containing `OMA.solution` and two `decide +kernel` computations. Its stock verdict is null. A component success cannot close those missing computations.
5. **E107:** The support audit established 182 distinct direct-semantic cases at its checkpoint, leaving 808; the original Boolean accounting was separately 143/847. Session-3823 claimed the residual-bank verification and semantic adapter. Refresh the live shared branch before taking any scope; do not conflate the two contracts or overwrite that work.
6. **E64 adjacent parent:** Straightforward source composition exceeded the 524,288-byte limit. The conservative analysis after candidate deduplication still exceeded it. This is a bounded source-size audit, not an impossibility result. A substantial checked refactor is needed; no parent proof claim was taken.

The final exact envelope, receipt-chain, canonical-path and live-ledger observations are preserved in `closeout/existing-deliveries/`. PR follow-up evidence is in `closeout/pr-followup/` and `closeout/last-pr-info.json`.

## Ownership and git handoff

All da78 claims on the five shared problem branches are completed/released. No new problem was opened. Every shared mutation used a native pull/rebase before a nonforced expected-head ref update, followed by immediate remote readback. Concurrent changes, especially session-3823's work, were preserved. Submission-fork changes contain only the single verified Lean proof; evidence and coordination remain in math-work.

Latest scoped commits at closeout: E64 publication `85f6fbaef15659d6d703479312e23d090072d0cf`; E1052 `72810b73c2152aac1614a7cb6000d8fb03b856b8`; E107 `a4e6384d3461e2cd555f604d66e0dd7f3b377bf8`; A247824 `4db350377f756ad9bbbf6f2c501860ea41da3562`; arXiv reconciliation `935c532a01f6e94d8b8a56006827c3e45843fb3a` with later live owner closeout `d902f599d527dd840dc3be3e90a4c1c740e22496`.
