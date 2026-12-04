# Checked square recurrence and saturated column offsets

[Standalone run 47285514436](https://github.com/tharunekam/math-work/actions/runs/47285514436) succeeded on the first attempt at commit [cdd3704](https://github.com/tharunekam/math-work/commit/cdd37049f62d230dd9749050f64939f8478e751a). The pinned Lean 4.33.1 compiler checked three modules and the kernel audited 13 named declarations. All axiom lists are contained in the project allowance. The [raw compiler receipt](queue-and-column-lean-receipt.json) has SHA-256 `9423da91798def92347de194c2083e47bf64301968d98c4fb1452fdb3798db6e`; the [selected job-log lines](queue-and-column-lean-log.txt) contain the module, declaration, and receipt records.

| Module | Declarations | Scope |
| --- | ---: | --- |
| [SquareQueue.lean](lean/SquareQueue.lean) | 4 | Uniform geometric domination for triangular recurrences and nonvanishing of their terminal sums. |
| [SquareCap.lean](lean/SquareCap.lean) | 4 | Lower bound for the explicit square holding coefficient, bound for its injection coefficient, conversion of the complex disk cap into the $w$-coordinate bounds, and nonvanishing for a triangular array with the square recurrence. |
| [SaturatedColumns.lean](lean/SaturatedColumns.lean) | 5 | Permutation of saturated columns, translation of every matching cost, translation of the finite attainable infimum, equality with the registered attainable-cost set, and the exact registered infimum identity under arbitrary column offsets. |

The square theorem applies to the recurrence in [the square identity](square-terminal.md) for all square dimensions and $|1-u|\le1/[3k(k-1)]$ inside $|u|<1$. Its kernel proof takes the triangular recurrence as a hypothesis. The column theorem works directly with the registered sInf-of-two-embeddings expression and is the deterministic step when subtracting column minima. The measurable probability coupling, the registered complex-integral identification, and the full all-dimensions disk remain open in Lean.
