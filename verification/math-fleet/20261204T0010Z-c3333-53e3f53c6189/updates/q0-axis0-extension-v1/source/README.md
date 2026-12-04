# Constructive extension for q0_axis0

Given any Boolean assignment whose 49 signed q0_axis0 input occurrences sum to 25, `axisExtend` computes the sum and carry bits of the 46 saved gates in order. Its final theorem states that this assignment agrees with the original on every variable ID through 9408 and satisfies the exact 629 clauses in rows 62339–62967 of the saved C3333 base formula.

| Theorem | Statement proved by the submitted source |
| --- | --- |
| `axis_allocation_certificate` | The imported list has 46 gates. At each gate its input IDs are available and its sum and carry receive the next two IDs. |
| `axis_extend_invariant` | The computed assignment preserves all IDs through 9408 and satisfies the assembled gates. |
| `axis_extend_input` | Evaluating all 49 original signed occurrences under the computed assignment gives their original sum, including repeated occurrences. |
| `axis_units_of_value_twenty_five` | A weighted output value of 25 forces all six saved terminal units. |
| `axis_auxiliary_extension` | A boundary sum of 25 suffices to construct the required old-ID agreement and exact formula satisfaction. |

The six output IDs are 9455, 9479, 9491, 9497, 9499 and 9500 in ascending bit weight. The true weights are 1, 8 and 16. The proof imports the actual gate list, signed sum, clause formula and unit predicates from `Q0Axis0Soundness35Review`. It invokes the generic fold invariant from `CrossFold35Review`, which passed in run 47297606184 with all 87 reports.

The static check compared all 629 imported Lean clause rows to the same rows of the saved base CNF. It also compared the imported gate order with its allocation ledger and the signed input list with all 49 saved occurrences. Given the accepted fold packet and pinned q0 source, a future check of the combined dependency closure would cover 10 modules and 102 reports, including these five new declarations.

This is a source preparation. The q0 soundness import passed in run 47299422591 with all 64 reports and all 23 recovery checks. This extension itself awaits Lean compilation and the five original-namespace axiom reports. Its hypothesis is the signed boundary sum for this one block. A geometric packing, a global CNF assignment, and the remaining counter blocks require separate arguments.

Run `python -B c3333-q0-axis0-extension-v1/verify_static.py --check-manifest` from the shared workspace for the source and data integrity check.
