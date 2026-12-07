# Complete degree-four output coverage through leading coefficient 100

The [degree partition](output-degree-partition.md) reduces degree-four output indices in the genuine P/3 plateau to input degrees 5, 6 and 7, after excluding the pure highest-monomial endpoint. The [quintic top-state calculation](../fresh-positive/quintic-top-results.json) excludes every quintic at leading coefficient below 400. The two-positive-exponent result excludes degree seven. Degree six with no linear term reduces to the [cubic leading calculation](cubic-leading-construction.md), completed through 600. The remaining signed sextic is governed by the [pure-square and missing-group equations](sextic-signed-construction.md).

The disjoint exact sextic runs below cover each positive output leading coefficient from 1 to 100 once. In this sextic branch the other coefficients have no prescribed magnitude bound, and the quartic output's quadratic coefficient is forced to be negative. A candidate in the second column satisfies the coefficient nonnegativity and middle pure-square constraints. The third column counts occurrences of a positive odd terminal input root after further signed-group inversion. No row yielded a complete identity.

| Positive leading coefficient | Nonnegative candidates | Positive odd terminal-root occurrences | Largest candidate terminal index |
|---|---:|---:|---:|
| 1–12 | 430 | 5 | 786 |
| 13–39 | 22,234 | 390 | 24,470 |
| 40 | 484 | 0 | 14,602 |
| 41–60 | 86,644 | 2,669 | 136,943 |
| 61–80 | 234,808 | 4,181 | 816,506 |
| 81–100 | 182,254 | 8,358 | 782,759 |
| **Total** | **526,854** | **15,603** | **816,506** |

Consequently the designated plateau class has no solution with output index of degree four and positive leading coefficient at most 100. This leaves larger leading coefficients and other algebraic and nonalgebraic families open. [Initial receipt](sextic-signed.json) · [13–39](sextic-signed-13-39.json) · [40](sextic-signed-leading40.json) · [41–60](sextic-signed-41-60.json) · [61–80](sextic-signed-61-80.json) · [81–100](sextic-signed-81-100.json) · [Batch runner](sextic_batch.py)
