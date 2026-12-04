# Two certificates for the 20 quadrant counters

Two shared gate graphs, together with 20 substitutions, reproduce **all 13,832 saved clauses** after the cross counter in the C3333 base CNF. The signed-axis graph has 46 gates and the area graph has 63. Each substitution preserves the order, sign and multiplicity of every boundary occurrence. This lets a future Lean proof reuse two incidence proofs across all four quadrants.

| Family | Slots | Boundary occurrences per slot | Full / half gates per slot | Terminal predicate | Rows per slot |
|---|---:|---:|---:|---|---:|
| Signed axis | 16 | 49, including 24 negative occurrences on a total of 43 distinct IDs | 43 / 3 | Six units fix the binary output to 25 | 629 |
| Area | 4 | 64 positive occurrences on distinct IDs | 57 / 6 | 102 seven-literal clauses enforce output congruent to 1 modulo 5 | 942 |

The slots partition base-CNF rows 61,397–75,228 and auxiliary IDs 9,283–11,258 in allocation order. Their 988 gates contribute 13,328 rows. The terminal predicates contribute 96 unit clauses and 408 residue blockers. The area constraints permit any representable value congruent to 1 modulo 5. Because an area input has only 64 occurrences, its possible satisfying input sums are 1, 6, …, 61. No particular one is asserted to occur.

## Reproduce the replay

Run from the workspace root with Python 3. The default replay consumes the saved strengthened DIMACS, verifies its SHA256, and reconstructs the canonical base header and first 75,228 rows. It also accepts an exact standalone base CNF via `--cnf`. The replay needs only Python's standard library, the two certificate files and the CNF.

```sh
python3 -B c3333-counter-template-certificate-v1/verify.py | cmp - c3333-counter-template-certificate-v1/VERIFIED.json
python3 -B c3333-counter-template-certificate-v1/verify.py --show-permutation axis
python3 -B c3333-counter-template-certificate-v1/verify.py --show-permutation area
```

The first command compares against the saved receipt, including each block's exact row interval, auxiliary interval, and SHA256 digests for its raw rows, ordered gates and signed boundary. To reproduce the small certificates independently from the frozen observation ledgers, run the following command. Add `--output-dir DIR` to write a fresh copy. The generator reads both hash-pinned ledgers, builds a graph *separately for each slot*, then requires exact within-family equality before discarding the redundant copies. The verifier does not import this generator or either ledger.

```sh
python3 -B c3333-counter-template-certificate-v1/extract.py
```

## Decode a slot

Each record of `slots.jsonl` contains its signed DIMACS boundary vector, template name, first and last fresh IDs, first row, last gate row, last terminal row, little-endian output IDs and terminal predicate. All row and variable intervals are inclusive. The signed-axis records also store the exact six terminal literals. For an area record the terminal clauses follow ascending forbidden seven-bit values, with a negative literal precisely where the forbidden value has a set bit.

In `templates.json` a gate row is `[level, input₁, input₂, …]`. All references apply to this slot only. A negative reference `-(i+1)` means boundary **position** `i` (zero-based), where the substitution supplies the literal and its polarity. A positive reference `r` means the fresh **positive** variable `firstFresh - 1 + r`. Gate number `j` (zero-based) emits relative IDs `2*j+1` and `2*j+2`, in sum/carry order. The final array contains output references in little-endian order. For example, the first q0_axis0 gate resolves three distinct position references to `[-3125,-3124,-3124]`, and emits absolute IDs 9,409 and 9,410 at rows 62,339–62,352.

The verifier checks occurrence availability at the gate's level, fresh allocation and all outputs left at the end. It reproduces the seven- or fourteen-clause gate formula and compares its DIMACS bytes to the original row, including repeated literals. It also evaluates the original terminal rows under all 1,536 possible output words across the slots. This exhaustive check is confined to the terminal bits. The graph conservation check is an algebraic certificate for arbitrary Boolean boundary assignments.

## Interface to the Lean proofs

For a gate at level `k`, set `w = 2^k`. Give each external boundary occurrence weight one. Form the terminal list by repeating output bit `i` exactly `2^i` times. In ledger order, concatenate `w` copies of `[sum,carry,carry]` for each gate on the left, and `w` copies of that gate's ordered inputs on the right. The verifier constructs an explicit permutation between

```text
boundary ++ weighted gate output occurrences
terminal ++ weighted gate input occurrences
```

For each right-hand index `j`, `right_to_left_zero_based[j]` selects the identical left-hand occurrence. Sorted indices cover every left position exactly once. The area permutation has length 640 and the signed-axis permutation has length 385. The verifier reuses the same family permutation on all its concrete signed substitutions. Complemented or repeated literals require no injectivity assumption. This is the precise list order used by the separate draft `Packing35.CounterLedgerConservationReview.incidence_conserves`.

The accepted Fold V4 helper (run 47297606184, 87 reports) already proves `Packing35.CrossFoldReview.extendGates_invariant` for any gate list satisfying `freshSequence`. It establishes gate satisfaction and preservation of the prior assignment. The accepted q0_axis0 soundness helper (run 47299422591, 64 reports) independently proves conservation and the exact terminal implication for that block. The 20-slot replay includes this slot as a reference. Both prior receipts are identified in `SOURCE-PINS.json`.

The remaining general implication is from the gate arithmetic and an incidence permutation to equality of the boundary and terminal totals. The named generic Lean draft addresses that implication. This packet records no kernel result for the draft. Applying it to the slots still requires checked template permutations, substitution into signed Lean literals, the exact saved clause instantiations, and the two terminal-predicate equivalences. Constructive extension then combines the accepted fold with those facts and with preservation of each earlier block under subsequent fresh allocations. The physical packing premises, the earlier CNF prefix, strengthening clauses and the other 39 budget orbits remain separate obligations.
