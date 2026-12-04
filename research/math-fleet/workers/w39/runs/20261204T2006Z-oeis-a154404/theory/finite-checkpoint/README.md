# Finite-height closure audit

`quantitative-closure-gap.md` proves the conditional covering criterion and the row-packet cost obstructions. `high-bit-search.md` reports the actual finite scope and distinguishes exact primality results from sieve rankings. The four fixed wheel inputs suffice for deterministic replay; their discovery by heuristic choice of residues is unnecessary to verify the result.

- Run `python first_joint_wheel.py`, `python finite_packet_cost.py` and `python finite_height_costs.py` for the exact 55-prime projection and fresh-product costs. The prerequisite wheel residue data is included in this directory. The finite experiment uses no external mathematical libraries.
- Run `bash replay-high-bit.sh` to regenerate all five raw ranking tables, the complete progression witness stream and the five-representation exact audit. The C++ sources require GMP and its C++ headers. The script verifies the SHA-256 hashes of the new outputs against the compact archived receipts. Its generated files are deliberately excluded from this archive. `observed-output.txt` records the original run summaries.
- To reproduce the pruning table, run `python verify-pruning.py`.

All four fixed inputs use unique positive Fibonacci and Catalan values. Exact candidate verification counts each registered pair of indices, including distinct pairs with equal sums. The numerical progression with 4,971,673 exact positive results is different from the separate 183,951,924-target ranking. No counterexample is reported. The analytic exponents used in the conditional criterion are proved in the preceding W39 theoretical checkpoint.
