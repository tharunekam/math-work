# The first admissible offset at every width

For any width N and left-hand seed i < N − 1, number the candidate first offsets by 0 ≤ j < 2N − 1. Lean proves that the original two-owner validity test accepts exactly the indices j different from i and N − 1 that satisfy j < i + N. The first exclusions prevent a repeated owner; the upper bound is exactly the distance constraint. The theorem works for every positive width admitting such a seed.

At width 36 the ten seeds 25–34 have respectively 59, 60, 61, 62, 63, 64, 65, 66, 67 and 68 admissible first offsets. Their sum is 635 of 710, leaving 75 immediately excluded. Lean independently checked the count, its sum and its complement without axioms. It also proves that any desired conclusion follows vacuously for every invalid offset in the two singleton ranges and the final tail. The general symbolic theorems use only the three standard axioms.

FirstOffsetFormula.lean and FirstOffsetCoverage.lean are independent of Mathlib and can be replayed with Lean 4.33.1 on a fresh directory containing these sources. For each module in that order run the commands shown in its JSON, with LEAN_PATH including the current directory. Both de novo builds produced identical object hashes. These files formalize the source formula in the registered certificate's first-step helper. A separate import of the actual registered definitions is tracked on the problem branch.

The three zero-key dictionary modules for seed 32 [35,36), seed 33 [33,34) and seed 34 [34,36) each compiled and passed standalone kernel replay. The declarations certifying their empty partial oracles depend only on propext. One nonempty dictionary for seed 26 also passed the same independent checks. The four raw native receipts include the second audit module for each data group.

The byte readback of the 42 published paths in research PR 775 is included, as is an independent packed dictionary check over all 339 groups, including the original seed 25. That audit verified the addresses and decoded values of all 116,754 normalization entries and 120,730 mask rows, including entries shared by groups. Their union reproduces all 3,214 source normalization rows, 3,444 source mask rows and 229,280 distinct rejection bits. Those numeric checks and the four native dictionary proofs have separate receipts.

W9061626 supplied the registered trees and original lookup algorithm. Session sess-20261208-2247-d20f94 proved the first-offset classification and independently reconstructed and verified the adaptive dictionaries.

RegisteredFirstOffsetCountsD20.lean independently reproduces the counts with verbatim offsets, valid and seedSt bodies checked against the original lookup source and the canonical width-22 proof. Both declarations passed a strict native compile and independent kernel replay with empty axiom lists. The receipt includes the source identity comparisons.
