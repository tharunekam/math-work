# Signed lines after eliminating 116 original mark-19 candidates

This calculation concerns the bare Bose specimen 323 under the additional assignment `D(393)=1865`. The independent donor disjunction selects original native row 7#1352. Every such completion must select one of the 15 mark-19 rows in `15-native-boundary.json`. The eight new complete root trees and `../cold-python-eight.json` justify reducing the previous 23 rows to these 15. The calculation quantifies over all fifteen and searches no descendants of a listed row.

For any signed long family of total (t), its three pair directions and the fourth point ([t]) span a projective line. A vector plane carrying the long family contains that four-point support. Distinct vector planes through the origin cannot contain the same nonshort direction. If two such planes contain (0,p,-p), these three common points form a line and (p) is short. Consequently a nonshort shared support point identifies the two vector planes, so their signed assignments must agree. In the local model the hole is itself nonshort. Enumerating the 468 feasible three-long-line partitions of a 13-point projective plane verifies this. All 75 host-identification witnesses here use a point already certified nonshort in the selected row.

The first projection excludes 106 signed long families. It checks 1,590 explicit row alternatives, consisting of 1,515 direct conflicts with a prescribed signed axis and 75 host identifications. The signed values allowed for the compulsory axis 112 are reduced to 648, 1259, 1312, 1359, 1390, 1413, 1777, 1808 and 1886. In particular `D(393)=1865` and `D(112)=1637` cannot both hold. The signs on the remaining mark-19 rows supply this binary exclusion directly.

A second pass uses 115 independently located bare forbidden conjunctions and the same fifteen-row cover. It excludes 103 signed families over the previous compact mask. The independent verifier checks 1,503 clause contradictions, 28 signed conflicts and 14 violations of the projective short cap. Three exclusions previously had individually published direct bare binary proofs. A third pass applies the independently certified 4,709 positive wing rules and 2,376 signed-successor rules. It excludes 591 further long families after 8,865 checked row alternatives. The final conditional mask contains 1,556,387 physical signed cells, SHA256 `fc6ba975b7cfaf2155174ee6cedd2f903d074f8b4961129f143c322ee028d547`. A mask bit indexed by `2187*d+t` equals one for a forbidden signed assignment; all bytes use LSB-first order.

## Replay

The predecessor master for 1,553,937 cells is stored in `frozen-1553937.json`. The absolute 665,484-cell archive is pinned at `867bb8ef779642da0b2b3e2a0cf94b171131874b`. Both are required to reproduce the exact novelty counts. The frozen three-input package exposes `rows.bin`, `authorized.tsv` and `bare.txt` with their SHA256 checks in `project-boundary.py`.

Use this directory as the working directory. Store the original signed directions as `../classes/bare.txt` and the host data in the same directory. Extract the two wing input JSON files under their local names `wing-short.json` and `wing-long.json`, from the repository paths and commits in `references.json`.

```sh
python -c "import json,zlib,base64; j=json.load(open('frozen-1553937.json')); print(base64.b64encode(zlib.decompress(base64.b64decode(j['raw_bitmask_zlib_base64']))).decode(),end='')" > 1553937.b64
python project-boundary.py ../classes/rows.bin ../classes/authorized.tsv ../classes/bare.txt 1553937.b64 absolute665484.json 15-native-boundary.json geometry-output.json
node verify-boundary.mjs 15-native-boundary.json geometry-output.json positive-output.json
python verify-logic.py
node verify-wings.mjs
```

The final two verifiers recheck the saved positive records `logic-qualified.json` and `wings-qualified.json`. The Python verifier reads published forbidden-clause files from their original immutable Git commits and caches them on disk. The Node verifier authenticates both wing tables, reconstructs each proposed direction in seven ternary coordinates and checks its eight thousand branch contradictions against the preceding conditional mask.
