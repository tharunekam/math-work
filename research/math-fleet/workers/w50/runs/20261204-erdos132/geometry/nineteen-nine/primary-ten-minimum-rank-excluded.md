# Complete search for the two remaining ten-endpoint diagrams

The saved searches for path diagram 194 and pendant-cycle diagram 198 are complete under the nineteen-site, one-rare-distance, nine-distance reductions recorded in common-mate-gap.md and the earlier contact catalogues.

| Diagram | Raw retained masks | Symmetry representatives | Search nodes | Raw surviving words | Final surviving words |
|---|---:|---:|---:|---:|---:|
| 194 | 480 | 254 | 138571 | 0 | 0 |
| 198 | 501 | 265 | 145866 | 1 | 0 |
| Total | 981 | 519 | 284437 | 1 | 0 |

Every saved frontier is empty. Both conservation identities hold in every case. The symmetry audit reconstructs all diameter-preserving cyclic rotations and reflections and maps each retained raw mask to its saved representative.

## The last word

Diagram 198 with mask 253 retains the word `357998764357998763589987378998678992456245242` in the immutable search output. Its restriction to sites 0, 3, 4, 6, 8, 9 has eight-level pattern `576421676577230`.

The 55 mixed Gram minors of these six planar points vanish. The exact certificate uses 11 nonzero integer multipliers. An independent BigInt polynomial expansion gives

```
sum multiplier[j] * minor[j] = 2*g2*g7*(g6+g7).
```

For strictly increasing squared-distance levels, the expression on the right is positive. Thus this word is impossible. The original search record remains in the audit bundle, together with the separate exact rejection.

Leaf198SixPoint.lean expresses the identity as
`2*(s 2-s 1)*(s 7-s 6)*(s 7-s 5)=0`.
Its current source at 08b6519d881ecde5aae2beeddf0a12c897fd4136 includes the equality-forcing and contradiction consequences. Native Lean checking and complete transport of the search rules remain pending.

## Reproducibility

The search snapshot is f3dca00c2f02e049fa61cbf13590434ec7ca1ee1. Diagram 194 used source d6006d9bc19c9d93cf6b292b1117e40456db3552. Diagram 198 used source 6f8cdcf5250b773b73be55247815ab7fede3973b. The eight input catalogue files are pinned at a32ac4e262fade261e10f742aea12cab86cbeadf. The exact Gram certificate is pinned at 57a1faab600532964c15346cee24bcc40b95d755.

The audit bundle contains every final state, the original catalogue mask counts, explicit symmetry witnesses and the Gram certificate. Run the standalone audit with

```sh
node primary-ten-minimum-rank-audit.cjs primary-ten-minimum-rank-audit-bundle.json
```

This commit records a successful V8 audit of the complete bundle. The native Node process receipt is pending. The conditional 14/8 argument also excludes both diameter graphs through their vertex-cover number five. The explicit ten-point searches supply a separate finite route for formal assembly.
