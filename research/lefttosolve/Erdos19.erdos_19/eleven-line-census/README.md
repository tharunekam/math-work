# Eleven-line census and checked palette witnesses

All 593,407 ten-line parents produced 3,956,255 witnessed extensions and 354,149 distinct eleven-line models. Each model has eleven triples. The companion loss theorem bounds every admissible family by eleven large lines. General geometric coverage through all eleven levels remains under construction.

| Outcome | Models |
| --- | ---: |
| Fewer than twelve points in the support | 15,418 |
| Full support and an explicit five-coloring of the eleven large lines | 336,237 |
| A row permutation of an original checked thirteen-color completion | 2,494 |

An independent implementation validated all 354,149 original representatives, including their sizes, pairwise intersections, loss allowance, five-color digit assignments and all table references. It compared the exceptional cases to the actual rank-eleven bank in the adjacent `support-twelve-kernel-colorings` directory. All 2,494 bank entries occur exactly once. The final two levels together contain 947,556 representatives, 887,739 explicit five-colorings on full support, 51,922 smaller supports and 7,895 checked completions.

## Verify the data

After running the adjacent ten-line replay, use its uncompressed `models.ndjson` as the first argument below. Python 3.10 or later and Node.js reproduce the independent arithmetic check and the entire packed witness tape.

```sh
python replay-eleven-palettes.py /path/to/ten/evidence/models.ndjson evidence --regenerate-witnesses
```

The compact edge records encode each added mask and the rank of the original row-order permutation. Independently decoding every record reproduces the 255,529,847-byte parent stream with SHA-256 `7bd89d9389e676f37a4918e623661264fa43e3e7b62624094e2b98e62ba64370`. The ordered model stream has SHA-256 `aa3ca0ae89129e8c7909238c08b4bb2333e0d1c13a549728b41ee44bd5532d71`.

## Canonical row order

The original enumeration completed the first 293,076 parents. For large equal-color classes the continuation prunes a prefix only when every completion has a key at least as large as the existing best. `E19BitLowerBound.lowest_slots` and `consecutive` formalize the component bit bound. Traversal order is preserved, including which permutation first attains a minimum. All 15,542 original transitions through six lines matched on key, representative and first permutation. A separate C++ program exhaustively visited all 39,916,800 orders of the regular eleven-line child and obtained the same key and first permutation. The complete comparison is in `comparison.json`.

## Finite formal check

`E19PaletteJoin.page_models` and `append` combine checked pages into a single coverage theorem. The 4.33.1 Linux kernel accepted the four consecutive pages from zero-based model positions 2,880 through 3,135 and the joined theorem `E19ElevenCheckedPaletteRange.covers`. This interval includes the first exceptional reference, at position 2,976. Recreate these specific inputs with the adjacent ten-line page generator using `--name E19PaletteRankElevenRow --page-size 64 --start 2880 --count 256` and the rank-eleven input files. The bank and palette capture are separate from the geometric induction theorem.
