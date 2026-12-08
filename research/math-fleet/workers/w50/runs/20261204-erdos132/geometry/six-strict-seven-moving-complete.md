# The four additional moving sections at the strict seven-chord cutoff

The strict-cutoff census at key 7 in six-circular-smaller-palettes.json has 26 one-parameter forms with seven old chords. Comparing their exact torsion orders and normalized exponent/phase arrays against the 79 ordinary eight-cutoff forms leaves four additional forms, indexed 16,17,27,28 in that strict list. They are now graded by the same six-pin characteristic-zero joint-coordinate calculation as six-joint-continuous-high-complete.md. The grade allows one additional squared length in the full figure.

| Index | Torsion order | Exponent range | Off-axis records | Axial records | Realization-support atoms | Upper bound on all sites |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 0–9 | 0 | 120 | 104 | 12 |
| 17 | 2 | 0–3 | 10 | 117 | 74 | 13 |
| 27 | 5 | 0–2 | 0 | 114 | 96 | 11 |
| 28 | 4 | 0–2 | 0 | 110 | 70 | 11 |

The underlying saturation, physical-embedding, finite mutual-distance and optional-center arguments are those of the ordinary high-chart certificate. None of these four charts has an exceptional free line. The low quotient-period cases excluded by the polynomial grade are covered by six-high-finite-cutoff-union.md. All other high one-parameter charts from this cutoff already have ordinary receipts. Thus the strict-seven and ordinary-eight one- and two-ray sections are covered at every angular parameter for six pins with seven or eight internal chord lengths, together with the separate finite grades. The high-dimensional torus families are separate.

Run `node verify_six_joint_coordinates.js --precheck --seven-cutoff 16 17 27 28` and compare the four lines to six-strict-seven-moving-receipt.jsonl. The bound for all four is strictly below seventeen.
