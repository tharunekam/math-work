# Bound case 10: original selected database and original units

**The numerical contradiction is proved in the Init-only projection.** The theorem `canonicalCase10` states that no Boolean valuation satisfies the original selected 9,538-clause database augmented with the exact 14 units at case index 10 (word 1106). It has no clause equality or reader agreement hypothesis.

The proof uses the complete `packedRows_eq` from the independently checked 49-block assembly. `BoundCore.lean` adds the original clause semantics, sound optimized resolution, lazy reader transfer and the original array case database to the same imported definitions. `BoundCase10.lean` checks the compact, untrusted eight-step certificate, proves `unitsAt 10 = units` from the complete original 990-word table, and derives the contradiction through `valid_of_reader_case` and `traceChecks_sound`.

All 52 imported module source hashes match the frozen hosted receipt. All 54 modules were rebuilt and replayed independently: 108 successful processes, nonempty object hashes, and no admitted declarations. The reported axioms are `propext` for the decoded trace and the unit equality, and `propext` plus `Quot.sound` for the resulting contradiction. The final module took 7.885 seconds to compile and 6.747 seconds to replay. The cumulative peak child RSS in the local check was 1,076,980 KiB.

## Boundary

This is a direct proof of the case's unsatisfiability in the projected semantics. It is **not** a proof that the original search-based Boolean reconstructor returns this particular trace. It does not prove the other 989 cases, a registered four-range hypothesis, or H2 with its actual imports. Those distinctions matter for reuse by other owners.

## Reproduce

Run `python3 reproduce.py /absolute/path/to/lean-4.33.1-linux` from this directory. The driver checks the pinned Lean commit and all 52 dependency source hashes, compiles and kernel-replays the modules in order, and writes a fresh `new-receipt.json`. The original receipt remains unchanged.

Credits: W9061580, W9061629, 2b25, bdd2, b23a and the named parent/certificate collaborators retain the original mathematics and certificate credit. This session supplied the optimized reader, complete data correspondence, compact replay and their integration. See the sibling fixed-trace-feasibility packet and canonical-chunks-proposal assembly for source lineage.
