# Archived corner blockers and the Lean pattern table

All 662 final clauses of the archived 56,519-clause corner CNF match their catalog rows, in the original order and with the original signed literals. Clause numbers are 1-based. The suffix runs from 55,858 to 56,519. Its 658 three-hole rows match the original row indices and all three literal cell codes in `PatternCatalogIndex35Review.lean`. The four remaining rows are listed below. Coordinates and catalog indices are 0-based.

| Original index | Clause | Two holes |
| ---: | ---: | --- |
| 26 | 55,884 | (0,3), (3,2) |
| 27 | 55,885 | (2,3), (3,0) |
| 230 | 56,088 | (0,0), (0,2) |
| 231 | 56,089 | (0,0), (2,0) |

The Lean code decodes each literal cell code as `(n / 64, n % 64)`. The corresponding DIMACS hole variable for row `r`, column `c` is `1153 + 17*r + c`. The replay checks all 289 positive coverage rows and all 5,120 tile–hole exclusions they require. Together they force a hole variable true exactly when every listed covering tile is absent.

For a hole assignment (H) and catalog set (S), the three negative literals in a three-hole row all fail precisely when (S) is contained in (H). With the catalog model’s at-most-three-hole premise this means (H=S). Each two-hole row also has all 287 outside hole variables positive. Its whole clause fails exactly when (H=S), even without a cardinality limit. An extra outside hole satisfies that row. The replay verifies exact clause bytes, checks all 438,244 catalog-assignment/clause pairs, and tests all 1,148 one-hole extensions of the four two-hole patterns.

Run `python3 -B c3333-corner-blocker-bridge-v1/replay.py` from the workspace to reproduce `RESULT.json`. Only the CNF member of the pinned archive is read into memory. The other inputs are the saved witness-projection JSON and the frozen original-name Lean source. The earlier generator audit compared normalized clauses, and the Pattern audit compared Lean rows with the JSON table. This replay joins their ordered, signed data. It supplies an external finite check. The physical packing-to-CNF interpretation and kernel proof of catalog exhaustiveness remain open.
