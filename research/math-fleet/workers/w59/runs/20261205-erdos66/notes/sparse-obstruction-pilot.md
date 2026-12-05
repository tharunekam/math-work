# Sparse verification of a frozen prefix

The two-leaf pilot checks the H4377 donor frozen below 4060 against the ordered-representation envelope through row 4377. Its 54 selected rows constrain 318 Boolean variables. One branch requires at least 52 from a weighted sum whose maximum is 50. The other requires at least 24 from a sum whose maximum is 20.

The converter verifies the integer split tree, packs each selected row into a positional integer, and checks every decoded signed coefficient against the direct sum of its weighted rows. A guard digit prevents borrowing across coordinates. The Lean modules prove the packing identities and the two strict leaf inequalities with the kernel, then apply binary case analysis and the frozen-row theorem. The action must compile the final theorem and report its axioms for the formal result to count.

From the run directory, the following commands reproduce the committed pilot sources.

```sh
pilot_dir=$(mktemp -d)
python search/make_sparse_obstruction.py \
  search/intermediate/horizon-4377.json \
  search/relaxations/binary-boundary-4378-4060.json \
  --chunk-leaves 2 --output-dir "$pilot_dir"
for source in "$pilot_dir"/*.lean; do
  cmp "$source" "bridges/$(basename "$source")"
done
```

The existing bridge action discovers imports, compiles with warnings treated as errors, and checks every module's axiom report. The full cutoff-3873 tree can be audited by supplying its donor and certificate without an output directory. That mode checks all packed coefficients, counts Lean modules, and reports the total and maximum module size. File-producing runs first compute their exact output size and check it against `--max-total-bytes`.
