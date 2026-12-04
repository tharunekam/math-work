# Pattern transpose by adjacent row pairs

The post-12 diagnostic run 47302215644 localized the failing test to `pattern_transpose`. Its compiler process exited with signal 9 after 21.017 seconds and the cgroup registered an OOM kill. Bounds, containment, no-fixed and flags all passed. The full diagnostic retained 72 of its 73 reports.

The full candidate replaces only the public proof body of `Packing35.PatternNormalizationReview.pattern_transpose` and inserts private support immediately before it. All 26 original public signatures and all 26 reports remain in their original order. All 658 literal rows, the transpose index table, their definitions and the other 25 public proof bodies remain byte-identical. The 5,027-byte isolated module imports the previously accepted L8 diagnostic and presents the same repair in its own namespace.

`pairsOK` consumes two rows at a time. It checks that the transposed coordinates of each of the three entries in row A occur in row B and checks the reverse inclusion. These are comparisons between pairs of naturals, with decoding by quotient and remainder modulo 64. A final lone row makes the scan fail. The only closed kernel reduction in the new proof checks `pairsOK catalogRows.toList = true`. The scan performs no image or finite-set equality comparisons.

An induction obtains the facts for positions `2*k` and `2*k+1` from the list certificate. The existing parity theorem for `transposeIndex` selects the orientation for any index. A symbolic proof then establishes finite-set equality by membership in both directions. The reverse direction uses the involution of cell transposition to produce a preimage.

The independent Python replay checked 329 pairs, 658 orientations and 1,974 transposed-cell memberships. It also reconstructed the precise single source replacement. To reproduce the receipt from the frozen original sources, run the following in the workspace root.

```sh
python3 -B c3333-pattern-adjacent-pair-fallback-v1/prepare.py
```

The Lean source and its resource behavior remain untested. The isolated diagnostic retains the existing 180-second and 6 GiB limits. Full original-namespace acceptance still requires all 26 Pattern and 191 bridge reports.
