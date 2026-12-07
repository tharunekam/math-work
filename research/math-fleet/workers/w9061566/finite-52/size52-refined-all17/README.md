# Endpoint and residue constraints at cardinality 52

This experiment applies the independently established local defect bounds, the parity-resolved energy inequalities, and the joint convex hull of all three residue occupancies to the 329-site energy relaxation. It uses the signed rows discovered for cardinality 53 with the right sides recomputed for 52. For the modular constraint, the three occupancies sum to 52, leaving 1,431 possible triples. Each determines the two independent folded sum masses and the number of ordered same-residue pairs. Six equalities express the convex hull with an auxiliary distribution. The projected implementation adds supporting planes without auxiliary columns. Each plane is rounded and its support recomputed exactly over all occupancy triples before use.

The per-site variable of value r contributes a defect 6r + 7(r mod 2) − r². Coverage forces at least 292 defect units on sites 0 through 100. At least 19 of the greatest distinct sums lie above 100 because max(T) ≥ 164 and max(T) + T contains 52 distinct sums. The independent sharp 19-site endpoint estimate supplies a further 64. Thus the positive-difference squares sum to at most 6,764. The exact mathematical inputs and independent validations are preserved in the adjacent endpoint-rigidity and endpoint-parity-flow directories.

All 17 disjoint prefix classes reached an iteration with no newly violated square tangent. The 13 projected runs also reported no newly violated residue plane on the final iteration. The final upper bounds range from 534.5761812 to 566.0500459. Every value is positive, so whether a 52-point set exists remains open. The baseline and refined eight-round global controls gave 586.5335557 and 567.6695462, respectively. These are floating-point relaxation results.

| Branch | Five smallest elements | Formulation | Iterations | Final floating gap bound |
|---:|---|---|---:|---:|
| 0 | 0, 1, 2, 3, 4 | extended | 14 | 566.0500459 |
| 1 | 0, 1, 2, 3, 5 | extended | 13 | 558.9719579 |
| 2 | 0, 1, 2, 3, 6 | extended | 12 | 551.3919131 |
| 3 | 0, 1, 2, 3, 7 | extended | 12 | 544.6379635 |
| 4 | 0, 1, 2, 4, 5 | projected | 14 | 559.3155117 |
| 5 | 0, 1, 2, 4, 6 | projected | 15 | 556.0247091 |
| 6 | 0, 1, 2, 4, 7 | projected | 18 | 549.7339857 |
| 7 | 0, 1, 2, 5, 6 | projected | 14 | 553.6011577 |
| 8 | 0, 1, 2, 5, 7 | projected | 13 | 548.2928716 |
| 9 | 0, 1, 2, 5, 8 | projected | 13 | 544.7141288 |
| 10 | 0, 1, 3, 4, 5 | projected | 13 | 550.9133639 |
| 11 | 0, 1, 3, 4, 6 | projected | 17 | 551.5434802 |
| 12 | 0, 1, 3, 4, 7 | projected | 15 | 545.9762687 |
| 13 | 0, 1, 3, 4, 8 | projected | 12 | 542.3938407 |
| 14 | 0, 1, 3, 4, 9 | projected | 13 | 534.5761812 |
| 15 | 0, 1, 3, 5, 6 | projected | 15 | 545.8508775 |
| 16 | 0, 1, 3, 5, 7 | projected | 12 | 545.1737314 |

## Reproduce the transcript summary

From this directory, run `python3 verify_transcripts.py` and compare its output with `summary.json`. This standard-library replay checks the hash of the prefix inventory and records the hash of every solver transcript. It checks branch numbers, iteration order, solver statuses, monotonicity up to rounding, final stopping conditions and the extrema across all 17 branches.

## Rerun the numerical optimization

The adjacent size52-shifts/size52-shifts-research.zip contains the exact dependency tree used to execute the model. Extract it to an empty directory. From that directory run the following commands with NumPy and SciPy installed.

```sh
python3 size52-refined/combined_relaxation.py 40 --branch 0
python3 size52-refined/combined_relaxation.py 40 --branch 4 --project
```

Use the extended formulation for branches 0–3 and the projected formulation for 4–16. The cap of 40 iterations permits each recorded run to reach its stopping condition. The first four transcripts predate the addition of the projected-mode output field. The model inputs and optimizer are in the archive. The adjacent size52-shifts directory records the separate nonzero-shift separation experiment on branch 0.
