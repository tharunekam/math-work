# The 53/59 exterior case on 90 sites

Index the sites from 0 to 89. Read the first six sites from left to right as the low bits of 53, and the last six from right to left as the low bits of 59. The exhaustive finite search gives maximum population 40. Reflection gives the same maximum with the two exterior words interchanged.

The witness mask `1066996438249579566853288629` selects 18 positions in the left half and 22 in the right half. Enumeration gives three maximizing boards with these half-populations and five with populations 21 and 19. All eight are in `numeric-receipt.json`, together with a four-term progression for each of the 400 single insertions.

## Upper bound

Let $L$ and $R$ be the populations of the two 45-site halves. The two ends require four points in the left half and five in the right. By retaining these nine points and deleting optional points in each half, a board with $L+R\geq41$ would contain a subboard of one of these eight sizes.

| Left | Right |
| ---: | ---: |
| 24 | 5 |
| 4 | 24 |
| 23 | 18 |
| 18 | 23 |
| 22 | 19 |
| 19 | 22 |
| 21 | 20 |
| 20 | 21 |

For each size, the partition branches on a physical site being absent or present. After each inclusion the search removes sites that would complete a four-term progression. The 20-site mask-capacity theorem bounds the maximum number of further points in each block. The independent incidence verifier reconstructs every leaf from its physical masks and tests all applicable progressions. The eight trees contain 12,455 leaves and 12,447 explicit cuts. Their complete Boolean searches visit 11,475,930 states.

## Reproduction

Run these commands in this directory with Node.js.

```sh
node incidence.mjs
node write-sources.mjs generated
```

The second command regenerates 638 partial Lean modules, the calibration and the two final upper-bound statements. It checks the SHA-256 of every generated source against `source-manifest.json`. The ordinary checker restores the original 20-site certificate, compiles with Lean 4.33.1, checks axiom dependencies, and verifies the source and object hashes from all 32 groups before importing their results.

The published mathematical claim here is the finite computational result. The kernel run tracks both oriented upper bounds, attainment, and the single-insertion maximality of all eight listed boards. The universal 90-site upper bound remains a separate open verification target.
