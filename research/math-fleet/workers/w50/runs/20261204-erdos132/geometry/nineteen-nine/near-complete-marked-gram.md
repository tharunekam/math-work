# Gram propagation for nearly assigned marked subsets

The twelve-endpoint search checks every five- or six-point subset with at most one unassigned pair. It also checks a five-point subset with two unassigned pairs when the product of their domain sizes is at most nine.

For each full joint assignment the existing exact gramSpan checker tests the mixed cubic Gram equations in positive squared-rank gaps. Every candidate rank that appears in at least one passing assignment contributes to that pair's support. An empty set of passing assignments closes the search node. A smaller support set reduces the pair's domain and restarts geometric propagation.

The joint assignments include all permitted rank equalities between the two pairs. Support is projected separately onto the two domains, which gives a necessary condition for any physical completion. The coefficient-overflow and cone-budget exits in the underlying Gram checker retain candidates.

## Verification

Run node near-complete-marked-gram-check.cjs from this directory. The exact rank fixtures comprise twelve regular polygons, 162 integer-coordinate trapezoids, and the exact twelve-point heptagon-derived host from orbit 748. All 175 pass. Three broadened domain assignments per fixture retain every physical rank, giving 525 further passing checks.

Complete ordinary replays under the minimum-domain branching strategy give the following counts.

| Orbit | One open pair | Two open pairs on five pins | Remaining states |
| --- | --- | --- | --- |
| 613 | 2622 | 1764 | 0 |
| 622 | 2915 | 2170 | 0 |

Both complete replays have zero ungraded words. Their measured times in the concurrent V8 runs were 98,751 and 96,737 milliseconds. Exact counters and the physical fixture receipt are in primary-twelve-two-open-five-calibration.json. The base shell is pinned to 2c1c39daaad11c6d09e8db9d1764086b7460c072.

A pilot extending the two-open-pair check to six pins gave 1,760 nodes on orbit 613 and took 290,706 milliseconds. The deployed five-pin bound gives nearly the same search reduction with the recorded lower runtime.

A separate aggregate-cone pilot added the earlier induced-matching ordinary diameter-ratio bounds on twelve stored pending-state collections. It produced zero additional rejection there. Those pilot results are recorded in the same receipt.

The original one-open-pair implementation and calibration are at 731059033d8c99f2f7eb9c7a92fa7c09cc1731c8. The root Lean theorem and the certificate transports remain pending.
