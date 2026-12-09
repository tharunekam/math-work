# The complete ten-line census on twelve vertices

The original W632 row enumerator gives 593,407 distinct representatives at rank ten. Its 156,964 preceding representatives produce 1,691,009 extension witnesses. The two ordered streams preserve every model, predecessor, added line and row permutation. The enumeration and color evidence are reproducible computational results. General Lean coverage of arbitrary input families through all ten layers remains open.

| Verified outcome | Original models |
| --- | ---: |
| Uses fewer than twelve vertices | 36,504 |
| Explicit five-coloring of the ten large lines on full support | 551,502 |
| Exact row permutation of a model with a checked thirteen-color completion | 5,401 |

An independent Python pass checks ten distinct masks, every pairwise intersection, the loss budget, support, and the appropriate color assignment or table reference for every model. Every one of the 5,401 original full-color cases occurs exactly once. Of the complete catalogue, 113,973 models have ten triples and 479,434 have nine triples and a quadruple. The full-color witnesses for the exceptional models were kernel-checked in the adjacent `support-twelve-kernel-colorings/rank-ten` archive.

`E19PaletteDecision.five_sound` turns an accepted packed witness into a total map to `Fin 5` separating distinct intersecting large lines. `certified` and `cover_page` prove the smaller-support, five-color or checked-completion conclusion for every accepted page member. All five declarations passed the stock Lean 4.33.1 kernel. Four independently rebuilt stock-kernel pages contain consecutive original model positions 6,784 through 7,039, including the first exceptional table reference at 6,848. The saved tape covers all 593,407 positions.

## Replay

From this directory run the following with Python 3.10 or later. Adding `--regenerate-witnesses` uses Node.js to reconstruct the complete five-byte-per-row tape and compare its SHA-256 digest to the preserved original.

```sh
python replay-ten-palettes.py evidence --regenerate-witnesses
```

The page generator accepts the restored model stream, witness tape, original model table and original packed full-color codes, in that order. The range is zero-based, with an exclusive upper endpoint. To regenerate the four included native pages, run

```sh
python make-palette-pages.py evidence/models.ndjson evidence/palette-witnesses.bin evidence/models.txt evidence/codes.txt pages --name E19PaletteRankTenRow --page-size 64 --start 6784 --count 256
```

Lean imports `E19Packed` and `E19FastPacked` from the adjacent original source archive. Compile those two modules in that order, followed by `E19PaletteDecision.lean`, with the original Linux Lean 4.33.1 release at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Then run `python check-palette-pages.py /path/to/lean pages /path/to/compiled/modules` to rebuild all requested page theorems.
