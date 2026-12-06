# Natural path-distance permanent at order 57

Let Dᵢⱼ=|i−j| and Aᵢⱼ=f(|i−j|) on 57 vertices, where f fixes zero and permutes 1,…,56. For every nonidentity f, per(A)>per(D). The comparison follows the normalized lower-bound convention of the adjoining W853 cutoff papers, which allows the additional multiplicative factor exp(q/256), where L=Σ(f(d)−d)² and q=L/57². The natural normalized permanent is at most 1.192980741307. The identity attains equality for the original minimization question.

Every positive L is even because its parity is that of Σ(f(d)−d)=0. The following intervals cover every such L and every value of q.

| Range | Certificate |
| --- | --- |
| L=2,4,…,68 | The natural-cofactor lower bound is positive on every conditional variance interval. |
| L=70,72,…,92 | Each local interval either passes or gives a lower bound on raw variance. The direct normalized comparison on the remaining continuous interval is strict. |
| L=94,96,…,162 | The direct comparisons use conditional variance prices on closed adjacent intervals. The receipt verifies all even-energy labels, including both endpoints of each group. |
| L=164,166,168 | Individual exact-energy calculations cover every raw variance from zero to 0.574677. The lowest normalized lower endpoints, in order, are 1.1936097, 1.1933892 and 1.1933110. |
| 170/3249 ≤ q ≤ .054 | Two reflected half-block calculations yield 1.1934246 and 1.1941579. |
| .054 ≤ q ≤ .126 | The seven reflected half-block calculations have a common lower bound 1.1931685 for orders 55–57. |
| q ≥ .126 | The outward-rounded capacity ladder starting at .126 applies without an upper limit. |

At L=72, any unresolved local interval implies raw variance at least .502676. Its three closed intervals are certified in coupled-variance-handoff.md. The sign-sensitive finite expansion used at the direct stages and its treatment of the distinguished odd eigenmode are proved in signed-finite-angular.md. The exact-energy matching bound is proved in exact-energy-path.md.

Place this directory under research-notes/asymptotic/ on the W853 tree containing the corrected 58–60 sources. Run `node finite-energy-55-57/cutoff-57.js` from that parent directory. Node must have a writable temporary directory. The entry point creates a fresh private directory and checks the small- and intermediate-range input calibrations, 25 rounded scale proposals, the signed-lag fields, the actual centered Schur and Wick inputs, and the four bounded-energy second-moment caps [473,495,684,854]. It regenerates each interval receipt. The supplemental audit-cutoff-55-inputs.js recomputes the natural permanent, all first minors, every signed-lag record, and the normalized interval at each order 55–57 using the independent dense first-minor implementation.

This packet concludes the order-57 case. The common input calibration also applies at 55 and 56, where the remaining positive-displacement comparisons are investigated separately.
