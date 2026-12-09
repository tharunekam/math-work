# Gram propagation for one unassigned pair

The twelve-endpoint search now checks every five- or six-point subset whose pair ranks contain at most one unassigned edge. For that edge it calls the existing exact `gramSpan` check separately on every remaining rank and retains the union of the passing values. A zero support set closes the search node. Any reduction restarts the existing geometric propagation loop.

Each value rejected by `gramSpan` violates a necessary polynomial identity for planar squared distances with strictly positive consecutive rank gaps. Fixing the other pair ranks makes this a sound domain reduction. Its use preserves the previous canonical edge order and the disjoint pending-state partition.

The checker reuses the mixed Gram minor equations and signed-row elimination in `marked-convex-gram-span.cjs`. The previously implemented conservative coefficient and cone-budget exits continue to retain candidates. The full seven-point excluded-pattern test remains enabled after this propagation.

## Verification

Run `node near-complete-marked-gram-check.cjs` from this directory. The exact rank fixtures comprise twelve regular polygons, 162 integer-coordinate trapezoids, and the exact twelve-point heptagon-derived host from orbit 748. All 175 pass. Three broadened domain assignments per fixture retain every physical rank, giving 525 further passing checks.

Complete ordinary replays at the existing minimum-domain branching strategy gave the following counts.

| Orbit | Previous nodes | With propagation | Remaining states |
| --- | ---: | ---: | ---: |
| 613 | 3555 | 2622 | 0 |
| 622 | 3569 | 2915 | 0 |

Both have zero complete ungraded words. The complete counters and sampled pending-state reductions are recorded in `primary-twelve-near-gram-calibration.json`. The common source before this change was the aggregate-length installation at commit `d04daf214332d8c8641dc552006a5542bc244456`.

These checks are ordinary exact computational certificates. The main Erdős132 Lean root still contains one outstanding proof hole.
