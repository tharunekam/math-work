# Modular circuit support — candidate checkpoint, not a signed return

Owner `mo364725-modular-circuit-20261205t1439z`, generation 1. Official operations readback revision 2436 still shows this holder with expiry 2026-12-05T16:09:35Z; W112 generation 2 continues the unrestricted original. The guarded heartbeat for this exact source is run [47534845044](https://github.com/tharunekam/math-work/actions/runs/47534845044), pending. No new claim or release.

Source commit [75d66eb](https://github.com/tharunekam/math-work/commit/75d66eb618865bdd26242ea9cf3c7c93477eae92), Git blob `15115beb56367749aa0df3470bf624450996bfdc`. The checker inherits the strictly pinned successful single-exchange workflow, Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The source scanner enumerates 16 candidate theorem declarations:

- `W112.ModularCircuit.full_column_minor`
- `W112.ModularCircuit.rank_loss_minor`
- `W112.ModularCircuit.rank_loss_minimum_size`
- `W112.ModularCircuit.displayed_rank_le_intrinsic`
- `W112.ModularCircuit.disjoint_support_bound`
- `W112.ModularCircuit.coefficient_support_disjoint`
- `W112.ModularCircuit.no_small_disjoint_modular_circuit`
- `W112.ModularCircuit.rank_loss_of_kernel`
- `W112.ModularCircuit.support_rank_loss`
- `W112.ModularCircuit.reduce_relation`
- `W112.ModularCircuit.independent_columns_of_le_rank`
- `W112.ModularCircuit.rank_drop_minor_of_bound`
- `W112.ModularCircuit.rank_drop_lower_bound`
- `W112.ModularCircuit.no_failed_two_prime_cut`
- `W112.ModularCircuit.common_basis_index_one`
- `W112.ModularCircuit.no_small_integral_circuit`

## Mathematical scope and audit

* A rationally full-column-rank rectangle has independent coordinate rows, selected from the existing row family. The determinant is nonzero over the rationals and thus nonzero over the integers. A rank loss after reduction forces every such selected determinant to vanish in the residue field, hence to be prime-divisible in the integers. A repeated selected row would force determinant zero, so the witness is an actual row embedding. For an arbitrary rank drop above k, extract k+1 independent actual columns from a basis contained in the column family, then apply the full-column argument. This avoids replacing physical rows or columns by arbitrary linear combinations.
* For an integral relation on a minimal rational circuit, the two modular reductions are required to be nonzero. The coefficient set ±2, ±3, ±4 makes the binary and ternary nonzero supports disjoint. Each is a proper subset since the other is nonempty. Restrict each reduced kernel vector to its exact support. The assumed first possible nonzero divisible physical minor orders five and eight force a total of at least thirteen columns, contradicting the length bound twelve. The module does not certify those physical minor bounds or automatically infer primitivity of a relation.
* In the intrinsic rank-cut arithmetic the intrinsic rank of the reduction is an upper bound for the displayed physical rank, not an equality assumption. A failed cut implies strict losses in both fields; the independent generic minor witness forces ranks at least four and seven respectively, contradicting a failed cut at total rank at most eleven. The exported arithmetic theorem does not formalize the matroid intersection theorem. The index-one conclusion assumes the positive integer factorization of a projected nonzero determinant, the bound four and index prime to two and three; it does not assert that a common intrinsic basis has physical determinant ±1 in an unsaturated ambient lattice.

Latest strict source run [47534742437](https://github.com/tharunekam/math-work/actions/runs/47534742437), job 145719546744. Last readback: queued, no artifacts, no native Lean verdict. Earlier candidate runs 47534258010 and 47534512335 are different source revisions and must not be used as verdicts for this final candidate. Local Lean is absent and local GitHub DNS is unavailable. Require exact native compile with warnings as errors, raw source hashes and all 16 standard-axiom audits before signed RETURN and owner acceptance. No unrestricted original theorem or upstream submission is claimed here.
