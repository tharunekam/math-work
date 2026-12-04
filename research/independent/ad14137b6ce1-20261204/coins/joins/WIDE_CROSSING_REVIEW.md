# Extended exact crossing counters: arithmetic review and replay

The frozen 128-bit implementation is `exact_crossing.cpp`, SHA-256
`980c9bde3f740bd31a8a51480989bcc02a083a84906c8a06bf87f44b0c3edcee`.
Its scope and scalar/right-derivative semantics are reviewed separately in
`EXACT_CROSSING_REVIEW.md`. The larger tables use explicit generated variants;
they do not silently run the original beyond its width limit.

The wide header replaces each count by a fixed array of unsigned 64-bit limbs.
Each addition propagates carry and checks that final carry is zero. Every
count is nonnegative, so a layer mass bound of 2^width bounds each accumulated
entry. The configured four limbs support widths through 255. The selected
wide and targeted tables use no width above 232. The receipt additionally
binds the generator, headers, original counter and generated source.

The paged layers map a direct state key to an active-count position. Clearing
a layer resets every active slot before reuse; stale counts are not aliased.
Relative scalar differences and slope differences obey the same recurrence
as the frozen source. The direct keys remain within signed integer range in
the supported domain: the scalar difference lies in an interval of d+1
values, slope difference lies between 1−width and 1, and their modular
relation restricts the pair count to order width+d rather than their product.
The configured four-limb tables stay within the width-255 domain.

The targeted variant adds a necessary feasibility test. At a crossing with
reduced price a/d and budget m, positive derivative requires an integer k≥1
with P=m+(d−a)k and N=m−ak. Independent bounds on future P, N and P−N give
an interval of possible k. Rejecting an empty interval is safe. Bounds at the
full horizon also apply to earlier reported widths, since appending zero bits
preserves the optimum pair. Integer floor/ceiling division and the explicit
clamp k≥1 preserve this necessity in negative endpoint cases.

An independent Python dynamic program on absolute neighboring optimal pairs
was run at widths 82, 83, 130 and 137, with and without target pruning. All
recorded matches passed, including a width-137 count larger than 2^128. The
replay report is `wide-crossing-audit.json`; its program is
`verify_wide_crossings.py`. The later independent endpoint counter matches
128 additional high-budget cells, as recorded in `endpoint-crossing-audit.json`.
The endpoint implementation supplies a crosscheck, not a new premise for the
frozen middle-height choices.

## Exact reproduction

Run from this directory with Python 3 and a C++ compiler:

```sh
python build_crossing_wide.py /tmp/coins_exact_crossing_255 4
python disjoint_crossings_wide.py /tmp/coins_exact_crossing_255 31 34 125 145 wide-crossings-budget31-34.json
python build_crossing_targeted.py /tmp/coins_cross_target255 4
python disjoint_crossings_targeted.py /tmp/coins_cross_target255 33 43 128 184 targeted-crossings-budget33-43.json
python disjoint_crossings_targeted.py /tmp/coins_cross_target255 44 54 170 232 targeted-crossings-budget44-54.json
python verify_wide_crossings.py /tmp/coins_exact_crossing_255 /tmp/coins_cross_target255
```

The wide generated source SHA-256 is
`65264ffe57e423184eda31b701d9490c930fea06ac7bcdb5b80081e0cba90fe8`.
The targeted generated source SHA-256 is
`c65dc3d3e55ae59f70c933922cd6e928fd4f11c57f9df32e03eb3fc0131abd2c`.
The three frozen output hashes, in the order above, are:

- `180d8773c8430d4cb19f4e40ffd2e4eaba2a18013ad3b3eb10d9650b554fd61f`
- `95231711dab58c5693035a7e69d564557723bcc7eb58c9bfa6c8f415be026a0e`
- `e425af3e49321d6f4765ac7f13cb3a3a5529d0c2cad2fbccf16f2e04e50aa202`

These are exact finite counts under the separately audited signed-dual
theorem. They are paper/computational inputs. This review is not a Lean
counting proof, an official root-checker verdict, or an upstream acceptance.
