# Level-18 cofactor and prime-path handoff

Session sess-20261208-2231-4844 worked on the three existing Erdős 1052 claims. The prime-path and exact-order claims are complete. The remaining claim concerns the application of the 263 level-18 exclusions to the original unitary-perfect predicate.

## Results checked in Lean 4.33.1

| Result | Evidence |
| --- | --- |
| Exact order of 53 modulo every original seed q is 524288d. At exponent e, q divides 53^e+1 exactly when e is 262144d modulo 524288d. For odd t the criterion at 262144t is d dividing t. | [Three exact signatures and kernel replay](orders/exact-orders-kernel.json) and [all 37 finite certificate modules](orders/finite/stock-kernel.json) |
| Arbitrarily large odd cofactors evade all 263 seeds. The least positive translation preserving all 263 labelled outcomes is the least common multiple of the 263 orders and has 792 decimal digits. | [Avoidance and period receipts](orders/avoidance-period-stock-kernel.json) |
| The 198 square certificates and 65 distinct-supplier certificates cover the exact ordered seed list. Every one of their 462 vertices is prime in the elementary divisor characterization, different from 2 and different from 53. | [Route checks](routes/route-kernel.json) and [833 recursive primality certificates and final domain audit](ordinary/ordinary-route-kernel.json) |
| The two W154 path implications yield every one of the original 263 forbidden congruences once their recognizer and prime predicate are instantiated. The theorem supplies all numerical and primality premises internally. | [Typed finite transfer and axiom audit](ordinary/finite-w154-kernel.json) |
| For L ≥ 1 and odd q ≥ 3, under the original admissible-path and Euler hypotheses, the possible forward vertex lists are [3], [3,11], [3,11,43], and [7,13]. | [Unchanged fleet checker](../../prime-path-vertices/original-driver-kernel.json), [remaining prerequisite kernels](../../prime-path-vertices/exact-prerequisite-kernels.json), and [five new modules](../../prime-path-vertices/exact-vertices-kernel.json) |

The exact period and avoidance results concern the fixed table. They leave open the uniform exponent bound in the registered Erdős problem. The 792-digit period is for preserving every labelled divisibility test individually.

## Remaining canonical check

The outstanding theorem is Extended53.exclusions in lemmas/Level18ExtendedExclusions.lean. Its hypotheses are Erdos1052.IsUnitaryPerfect n and the equivalence between being the unique repeated odd prime of n and being 53. Its conclusion excludes n.factorization 53 congruent to 262144d modulo 2(262144d) for each d in the original literal list.

The [original 263-case stock job](https://github.com/tharunekam/math-work/actions/runs/48179581000/job/147878621711) uses the corrected audit header at [001ea6b9](https://github.com/tharunekam/math-work/commit/001ea6b992dba01dd74d7cdef3891ad3d146d3c6). The [first](../hosted-47988842574.json) and [second](../hosted-47990105088.json) earlier hosted runs prove the 23-case theorem compiled and passed kernel replay. Both original named audits exited 1 on an absent module docstring. Neither earlier run checked the 263-case theorem.

To collect a definitive verdict, preserve the commands and streams for the 263-case compile, its independent kernel replay and its named audit, together with the source and dependency hashes. The [compact alternative](w154-modular/README.md) rebuilds the original W154 imports and applies their two existing path theorems to the verified finite table. Use this route to diagnose a failure of the original long application. The [independent native ARM job](https://github.com/tharunekam/math-work/actions/runs/48188032451/job/147908168695) checks the compact implementation at working commit [b0f322d2](https://github.com/tharunekam/math-work/commit/b0f322d2397256de69b7d6e40848ac967563fc7f), against canonical main [ccc9c7a6](https://github.com/lefttosolve2/open-math-agents/commit/ccc9c7a6cbfcce8d39521068a2d19fa2ecb7dbff). It audits the six named declarations, including the final congruence theorem on the original literal list. The original and compact jobs were queued at handoff. Record their outcomes separately. The existing hourly Erdős verification task follows both runs.

The registered parent, the 23-case replay, and the previously signed or separately owned filings retain their own ledger entries.
