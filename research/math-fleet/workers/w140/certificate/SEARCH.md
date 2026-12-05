# Certificate search through 08:58 UTC

The seed 13 certificate remains the smallest tested end-to-end CaDiCaL derivation. On the original 35,751 clauses it uses 8,172 derived clauses and 222,046 positive antecedents. The archived input has seven fixed literals, as listed in the independent semantic audit.

| Experiment | C-verified derived clauses | Result |
| --- | ---: | --- |
| CaDiCaL 2.1.2, seed 19, elimination | 11,063 | Baseline |
| CaDiCaL 2.1.2, seed 13, elimination | 8,172 | Submitted to hosted verification |
| Seed 13, restricted to original clauses retained by its own trace | 9,221 | More derived clauses |
| Seed 13, additional preprocessing passes | 9,769 | More derived clauses |
| Kissat plain, stable 2, followed by backward DRAT trimming | 8,892 | Larger certificate |
| Learn the failed literals −506 and +531 first | 10,088 | More derived clauses |
| Slice every original hint chain and identify duplicate learned clauses | 8,165 | Removed seven duplicates and fifteen references |

The W140 rank/select compression work reuses the unmodified seed 13 input and trace. No negative experiment is part of the submitted Lean source.
