# Erdős 1052 H2 kernel checkpoint

Lean verified a 544-row subtree of the proposed 20,960-row charge certificate. At depth 40, bound 3,967, integer parameter 140,737,488,355,328 and factors {43, 67, 103, 127, 157, 3,967}, the kernel proved that the cursor advances from 724 to 27,659. It then proved the corresponding mathematical `Supported` statement. The earlier 128-row checkpoint covers a separate interval beginning at 390,662.

| Checked source | Kernel check for the 544-row equality | Total wall time | Peak RSS |
| --- | ---: | ---: | ---: |
| Generic fused traversal and cutoff proof | — | 22.273 s | 6,218,064 KiB |
| Generic proof with the 544-row subtree | 81.1 s | 98.384 s | 7,101,956 KiB |

The 396,042-byte subtree source has SHA-256 `ff514c517332ce0bfdd2d688be5e345c9d63fa5ae431c051340f6094b0407498`. Its computation and support theorem both reported `propext`, `Classical.choice` and `Quot.sound`. All 29 distinct printed theorem audits used only these allowed axioms. The receipt and log hashes are in `KERNEL-544-MILESTONE-REVIEW.json`.

The generic source fixed two local proof obligations. An impossible option equality discharges the empty branch of subset traversal. The zero-numerator case reduces to an explicit natural-number inequality for the payment threshold. The independent audit checked that the executable definitions were byte-identical across these two proof edits. A full native replay of the optimized traversal separately matched every one of the 731,901 payment stopping decisions and consumed all 978,910 certificate bits.

The fixture imports Mathlib and includes the exact 1,284-byte H2 statement. Checking the entire depth-46 root against the actual catalog import and the unchanged official checker remains pending. The authorized repository is `tharunekam/open-math-agents`. No PR, merge or leaderboard credit is recorded for this candidate.
