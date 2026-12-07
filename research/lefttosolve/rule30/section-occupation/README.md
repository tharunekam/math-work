# Blank-section occupation on anchored Rule 30 trajectories

At widths 36, 40 and 44, the greatest possible fraction of time with every first-track bit white is, respectively, 1/4,096, 1/8,192 and 1/16,384. The maximum ranges over every initial pair of bit rows with the fixed western pair (0,1). A finite time interval admits explicit upper bounds as well.

| Width w | Denominator D | Upper bound C for D times the hit count minus the interval length | Initial second row in hexadecimal | Orbit period | Blank phases per period |
|---:|---:|---:|---|---:|---|
| 36 | 4,096 | 26,623 | `29bdfea57` | 8,192 | 0, 4,096 |
| 40 | 8,192 | 56,643 | `e919a44fe7` | 16,384 | 0, 8,192 |
| 44 | 16,384 | 122,623 | `fa31a92c2c7` | 65,536 | 0, 24,576, 32,768, 57,344 |

For every integer time interval of length N, the number H of blank observations satisfies D·H ≤ N+C. The table witnesses attain the three listed slopes. The additive constants are upper bounds.

## Computation

The update at site j>0 is newA[j] = A[j] XOR (A[j−1] OR B[j−1]), then newB[j] = B[j] XOR (newA[j] OR B[j−1]). An output pair determines its input uniquely by recovering sites from west to east. Thus every finite trajectory is periodic. Every trajectory that ever sees the blank section can be rotated to start there. Searching all possible initial second-row bits under a blank first row therefore covers arbitrary initial pairs and time origins.

At each western prefix the search stores all temporal hit phases in one common period P. Extending one site integrates two Boolean forcings. One implementation determines each resulting period from the parity of its forcing word. A second integrates four copies of the input history and halves the result wherever its two halves agree. Both try both possible initial second-row bits. Extending a prefix can only remove its blank phases. Once its hit count h satisfies hD ≤ P, all its extensions meet the target slope. The verifier checks that this has happened on every branch by width w, and independently evolves each witness in space.

For the finite-window bound at a terminal prefix, adding a full period changes D·H−N by hD−P≤0. A maximizing interval can therefore be cut to at most one period, and any nonempty hit interval can be trimmed to begin and end on hits. At times tᵢ,…,tⱼ inclusive, its excess equals D(j−i+1)−(tⱼ−tᵢ+1). The first calculation scans ordered hits across two periods using running prefix minima. The second calculates the maximum sum of a cyclic block of signed inter-hit gaps. They agree at every terminal prefix. Taking the largest terminal value proves the uniform bound for all extensions. At width 44, each temporal implementation visits 1,469,459 prefixes and stops on 734,730.

## Infinite widths

For any fixed infinite starting pair T, let h_w(T) be the hit fraction on its first w sites. These fractions decrease with w and depend on finite starting prefixes. Writing p_w = max_T h_w(T), compactness gives lim_w p_w = max_T lim_w h_w(T). Indeed, the nonempty closed cylinder unions with h_w(T) ≥ lim_w p_w are nested, so they have a common point.

All finite prefix periods are powers of two. For any starting pair its infinite blank-phase set E in the dyadic integers is the intersection of the finite blank-phase sets, and has Haar measure lim_w h_w(T). If finite fourfold-return obstructions hold at lags of unbounded dyadic valuation, every E has zero measure by continuity of translation applied to its indicator. Compactness then makes p_w tend to zero uniformly over starts. This sufficient infinite family remains open. The three exact occupation bounds above hold unconditionally. A full solution of the singleton center-frequency problem also requires control of the signed finite-ring diagonal.

Run `node verify.js` in this directory to reproduce both exact upper calculations and the full spatial witness cycles. All arithmetic uses standard JavaScript. The two-track connection to genuine singleton times is in [DiagonalReturn.lean](../first-wrap/DiagonalReturn.lean).
