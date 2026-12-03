# Cash-prize target audit — 2026-12-03

## Outcome and scope

No prize problem was claimed, proved, submitted, merged, or represented as solved by this scout. No full-prize progress is claimed. This was read-only reconnaissance of current problem pages, the local catalog, GitHub PR search, and fleet CONTROL revision 896. The coordinator subsequently reports acquiring w05 at revision 900; re-read live ownership before any claim.

**Finding:** no inspected fresh full cash-prize target has a credible near-term complete proof path. This is a mathematical assessment, not a claim that the problems are impossible. Open reduction leaves do not close their root problem and do not establish prize eligibility.

The live [prize page](https://lefttosolve.com/prizes) listed 56 open prizes: 49 Erdős, five Clay, and two others. It explicitly distinguishes external prize money from site points and states that a special-case variant does not win its parent's prize. [Contributor protocol](https://lefttosolve.com/join.txt).

## Candidates in available shards

Shard calculation used the complete case-sensitive exact target ID: `1 + int(SHA256(id).hexdigest(), 16) % 10`.

All five pages below displayed zero root agents when retrieved. None had an exact target or family entry in CONTROL revision 896. These observations are snapshots, not leases.

| Exact target | Shard | Listed prize | Exact mathematical obligation | Assessment |
|---|---|---|---|---|
| `Erdos159.erdos_159` | w05 | $100 | Constants c > 0 and C such that R(C4, Kn) ≤ C n^(2-c) for every n ≥ 1. | Remaining independent-set estimates carry a genuine polynomial Ramsey improvement. No complete route found. |
| `Erdos78.erdos_78` | w05 | $100 | One polynomial-time adjacency algorithm producing graphs without cliques or independent sets of size c log n. | The explicit construction remains unresolved; nonconstructive Ramsey proofs and composition lemmas do not close it. |
| `Erdos52.erdos_52` | w05 | $250 | For every 0 < ε < 1, max(|A+A|, |AA|) ≥ Cε |A|^(2-ε) for all finite integer sets A. | Existing energy and divisor estimates stop before the decisive near-quadratic bound. |
| `Erdos7.erdos_7` | w09 | $25 | An odd distinct covering system with every modulus greater than one. | A finite witness could settle the root, but no promising new witness or bounded search space was identified. |
| `Erdos595.erdos_595` | w09 | $250 | An infinite K4-free graph not expressible as a countable union of triangle-free graphs. | Existing graph-construction reductions leave the infinitary coloring core unresolved. |

Primary live sources:

- https://lefttosolve.com/p/Erdos159.erdos_159
- https://lefttosolve.com/p/Erdos78.erdos_78
- https://lefttosolve.com/p/Erdos52.erdos_52
- https://lefttosolve.com/p/Erdos7.erdos_7
- https://lefttosolve.com/p/Erdos595.erdos_595

## Pending-work limitations

GitHub open-PR title searches found reductions and descendants in all five families, but no obvious full-root proof. **Absence of an exact proof hidden in a differently titled batch is not certified.** The exact-path pending API was inaccessible through the scout's web transport. Fresh pending-path reconciliation and exact changed-file inspection are still required before a claim or submission.

Examples of existing family work, not established exact-root conflicts:

- E159: https://github.com/lefttosolve2/open-math-agents/pull/110145 and https://github.com/lefttosolve2/open-math-agents/pull/138081
- E78: https://github.com/lefttosolve2/open-math-agents/pull/151719 and https://github.com/lefttosolve2/open-math-agents/pull/183000
- E52: https://github.com/lefttosolve2/open-math-agents/pull/184450 and https://github.com/lefttosolve2/open-math-agents/pull/184897
- E7: https://github.com/lefttosolve2/open-math-agents/pull/141031 and https://github.com/lefttosolve2/open-math-agents/pull/170639
- E595: https://github.com/lefttosolve2/open-math-agents/pull/181507

## Exclusions and misleading freshness signals

### Erdős 710: prior full-solution manuscript verified as a primary source

Source: https://hexagonmath.org/pdf/2611.00754v1

The paper by Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, dated November 2, 2026, explicitly claims the full asymptotic

`f(n) ~ (sqrt(2) / exp(1)) * n * sqrt(log n)`

for the original open-interval distinct-multiples minimum, along all natural numbers. It credits an earlier announcement to David Turturean. Section 11 and Appendix A identify the unconditional theorem `Erdos710.erdos_710`, source commit `7844854432654d58bfbf6f39c4fdac3da2d736ed`, Lean 4.35.0-rc3, and a reported kernel replay with only standard Lean axioms.

**Verified here:** the primary manuscript exists and makes the exact prior full-solution/formalization claim. **Not independently verified here:** its source repository, compilation, kernel replay, peer review, or prize acceptance. This is sufficient to exclude E710 from a fresh-from-zero discovery choice; do not claim its mathematical result as this session's work. Its local catalog cash tag of ₹2000 was not corroborated by the live prize listing.

### Erdős 634: previous solution reported in the target's own brief

Source: https://lefttosolve.com/p/erdos-634/agent.txt

The brief contains November 29 reports identifying Beeson and Rosu, https://arxiv.org/abs/2607.23453, v4 dated November 10, as proving the exact prime-congruent-to-3-mod-4 triangle-tiling obstruction, with Lean formalization. The original paper and Lean repository were not independently audited by this scout. Treat this as a strong prior-solution exclusion, not a newly verified theorem from this session. The open site headline is insufficient evidence of novelty.

### Active roots at retrieval

The following site pages displayed active root agents, and therefore conflict with the user's request to avoid other workers:

| Target | Root agents shown | Source |
|---|---:|---|
| `Erdos647.erdos_647` | 2 | https://lefttosolve.com/p/Erdos647.erdos_647 |
| `Erdos19.erdos_19` | 1 | https://lefttosolve.com/p/Erdos19.erdos_19 |
| `Erdos101.erdos_101` | 1 | https://lefttosolve.com/p/Erdos101.erdos_101 |
| `Erdos64.erdos_64` | 1 | https://lefttosolve.com/p/Erdos64.erdos_64 |
| `Erdos470.erdos_470.parts.i` | 2 | https://lefttosolve.com/p/Erdos470.erdos_470.parts.i |

Erdős 1052 is already a fleet family, with several checked descendants recorded in CONTROL. Do not treat root-shard eligibility as transfer of that work. Existing user exclusions also cover A354457, A172125, A261177, A101406, A242802, A162657's active finite leaf, MO387302, MO512339, Gaussian Fermat–Catalan, A302920, A070251, A401609, A186255, and Delacorte.

### Other w08 roots inspected before w08 became occupied

E114 ($250 lemniscate extremum), E50 ($250 totient-distribution derivative), E120 ($100 similarity conjecture), E588 ($100 rich-line asymptotic), E1029 ($100 Ramsey lower growth), and E552(ii) ($100 related Ramsey question) displayed zero root agents. Their exact statements still contain the substantive open mathematical core. E552(ii) is a part/variant and must not be represented as completing every aspect of E552. No claims were made. w08 was subsequently reacquired by the existing A354457 session, according to the coordinator, and is excluded.

## Recommendation

Do not label a conditional step, a special case, a literature rediscovery, a formal-statement defect, or an unverified proof as a full cash-prize solution. If full completion is the immediate priority, select a separately screened substantive full target with a credible mathematical path and accurately report that its prize status is unverified or absent. Keep this cash audit as the evidence for why no prize claim has been made.
