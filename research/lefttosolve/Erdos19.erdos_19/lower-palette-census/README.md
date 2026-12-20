# Original six- through nine-line palette classifications

These four corpora comprise every model of the original W632 enumerator at ranks six through nine on twelve usable sites. A second geometric enumerator uses simultaneous incidence refinement and an exhaustive within-class line-order search. The two enumeration results match by an independently calculated incidence isomorphism for every original record.

| Large lines | Original models | Smaller support | Five-color witness | Twelve-color completion | Extension witnesses |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 4,823 | 1,901 | 2,921 | 1 | 12,568 |
| 7 | 22,745 | 6,168 | 16,529 | 48 | 64,315 |
| 8 | 88,232 | 15,982 | 71,883 | 367 | 207,324 |
| 9 | 156,964 | 21,196 | 135,148 | 620 | 420,183 |
| **Total** | **272,764** | **45,247** | **226,481** | **1,036** | **704,390** |

For all 1,036 hard cases, the explicit tables color the full family, including every uncovered pair, with at most twelve colors. Each of the twelve lines through the missing site receives its own color. The remaining assignments were found by searching for the line with the fewest possible colors and checking that the remaining lines at each site admit distinct colors. A separate read of all frozen Git objects verified **58,806 assignments** and **555,926 intersecting line pairs**, as well as all five-color and missing-site witnesses. The exact inputs, packed ordinals and per-rank hashes appear under `original/`.

The results use the original line order at every rank. In particular, extracting the 156,964 parent records from the full 96,276,918-byte authenticated ten-line parent stream gives exactly the 6,420,155-byte rank-nine model stream with SHA-256 `8dbfad1671e271c44a865a8f76b3464a18c9f24634808efba04ab902f347c8cd`. The original compressed parent file and its decompressed CRC32 were also checked.

## Replay

Run `python restore-original.py output` to reconstruct the plain original model streams, witness tapes and twelve-color tables from the Git packet. Run `node collect-original.mjs /path/to/w632-original-enumerate.mjs fresh` to regenerate both independent enumerations and the original-order witnesses. The collector authenticates W632's original source as Git blob `142afa1a4321b48c4c8416ea3bedc087cf9ecc78`. Compare the two outputs with `python restore-original.py output --compare fresh`.

The GitHub workflow restores the original Lean 4.33.1 release, validates the full numerical packet, checks every page in the kernel and joins the pages separately by rank. The final declarations `E19LowerRank6.covers` through `E19LowerRank9.covers` conform to the registered H3 catalog interface. Each has a companion `twelve` declaration carrying the stronger full-color table bound. Their native checker status and artifacts are recorded by the workflow.
