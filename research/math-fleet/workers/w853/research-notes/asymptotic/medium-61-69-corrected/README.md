# Corrected medium comparisons at orders 61–69

The production directory contains nine files to place together in the existing W853 research-notes/asymptotic directory. They replace the medium module of each of the four original order groups. All other project inputs are the published W853 source and calibration data. The potential force and its exact raw variance are priced against the same permutation. The three matrix changes from the historical failed cells are the unit connected dumbbell coefficient, the unconditional positive Fourier norm in its own block estimate, and conditioning on the true signed raw variance with group-specific natural Schatten trace bounds.

| Dimension | Tested energy range | q/variance rectangles | Exact minimum | Required minimum |
| --- | --- | ---: | ---: | ---: |
| 61–63 | [0.022,0.054] | 116 | 1.192915 | 1.192850 |
| 64 | [0.02246,0.04786] | 16 | 1.1928674 | 1.192755 |
| 65–66 | [0.023,0.054] | 14 | 1.1928711 | 1.192728 |
| 67–69 | [0.02049,0.054] | 12 | 1.1928094 | 1.192675 |

The 64 group has n²=4096 and integer energy L. The permutation identity L=2∑_{d≥1}∑_{j≤d}(f(j)−j) makes L even. In the original interval 0.022<L/4096≤0.048, the first possible L is 92 and the last is 196. Both are within the displayed closed interval, as are all intervening energies. The wider continuous cover in the table verifies every one of those 53 values.

For each shelf the shared checker computes a certified Hungarian pricing vector at each actual dimension. Each q/variance rectangle uses the smallest certified lower from every included order and variance slice. It computes its signed matrix comparison exactly, checks the applicable adjusted lower, then checks that for every open q segment and both endpoints the union reaches the certified variance ceiling. The independent verifier also tests all boundary endpoints and the midpoint of every successive pair of q cuts by integer arithmetic. Exact spectral moments, prices and graph catalogues were independently compiled, then the production verifier was restarted from the original source modules and original archived calibration triple. The resulting JSON bytes match. A further audit replaced lower rational truncation by a signed floor and rejected any negative square-root argument in the primary matrix cell. All accepted data bytes were identical for every order group.

Copy production/*.js and production/*.json flat into a working copy of the upstream asymptotic directory. From this evidence packet run:

```sh
node replay-normal.cjs /path/to/asymptotic 61 result-61.json
node check-range.cjs result-61.json
```

Repeat with 64, 65 and 67. The output uses compact JSON followed by a single newline. The result and its SHA-256 appear under results. Run the optional finite natural-scale reconciliation with `node check-natural-scales.cjs /path/to/asymptotic`. It compares the actual integer coordinate proposals of four source routines and then certifies each by its exact row residual and normalized row overlap. All 49 dimensions 51–99 had the same integers in all four routines. The maximal row residual was at most 467 trillionths, and the minimum raw overlap exceeded .424085373. These are sufficient for the cited multiplicative 1.000001 scale enclosure by the exact endpoint-ratio argument.

The upper-geometry records are separate. They recompute all 5 geometry-dependent published fields for each of the 70–79, 80–89 and 90–99 normal entries using the corrected finite-site helper. The outputs agreed exactly with their archived full object fields at 22, 18 and 18 distinct geometry caps, respectively. These comparisons do not replay other fields of those primary files. This packet resolves the stated medium calculation and finite geometry dependencies. Separate arithmetic ranges, analytic estimates, and a formal proof of the registered theorem have their own verification obligations.
