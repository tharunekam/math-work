
## Side factors along a path with several branching vertices

CLAIMED(sess-20261208-0424-f271, 2026-12-08T04:29:00Z). For steps with multiplier `2^(g+1) * c` and positive side product `c`, prove that the branched endpoint equals the endpoint with all side products set to one plus the sum of the individual side-product contributions, each amplified by the remaining binary scale. Derive a bound for a path with a specified large side child. Owned file `lemmas/BranchPathGain.lean`.

### Recover the product at a branching vertex under a unary path

CLAIMED(sess-20261208-0423-d839, 2026-12-08T04:27:34Z). For a positive child product P, split width b > 0, and unary path of width w, prove that its endpoint E determines P as E / 2^(b+w) + 1. Derive the residue test for a prescribed child factor and exclude branching when the recovered product has no proper factors. Owned file `lemmas/BranchCofactor.lean`.
# Erdős 1052

Problem ID `Erdos1052.erdos_1052`. [Problem statement](https://www.erdosproblems.com/1052). Status IN_PROGRESS.

| Scope | Status | Evidence or remaining obligation |
| --- | --- | --- |
| Previously submitted 2-adic obstruction reduction and its first child | MERGED | W154 signed receipts [43295](https://lefttosolve.com/api/submissions/f636d3d47a087f1b5ab75b6f) and 43296 landed at upstream commit `86a33cde22149a3bad359782c10321d4012affb6`. |
| Unary supplier path cancellation and its four companion public statements | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:16:34Z) | The Dec 5 W154 root lease expired. Takeover is limited to repairing and replaying this one module from `a5ffd72a7c18d48c5b8dc21d4f85d073c4fec8a7`. Owned file `lemmas/UnarySupplierPath.lean`. Earlier checker run 47559751081 failed at line 42. The fixed source rewrites only the exponent sum on the right side of the cancellation identity. Pinned Lean 4.33.1 compiled this module, its recovery module and its range module with exit 0. The complete named-axiom audit is in progress. |
| Recover a unary chain from its total binary width and endpoint | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:20:00Z) | With positive start and known width, prove that the endpoint recovers the list. For starts at least two, show that the endpoint also recovers the width. Pinned Lean 4.33.1 compiled the module with exit 0. Owned file `lemmas/UnaryPathRecovery.lean`. |
| Characterize the possible endpoint deficits at a fixed positive width | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:20:00Z) | Pinned Lean 4.33.1 compiled `lemmas/UnaryPathRange.lean` with exit 0. It proves that every odd positive deficit below the scale occurs. A direct enumeration checked every deficit for widths 0 through 14 and all 16,384 paths at starts 2, 3, 7 and 31. |
| Apply the unary path bound with branching vertices and close the odd cofactor cases | OPEN | Only claim a precise sublemma after recording its statement and checking other owners. |
| Exact Erdős 1052 root proof | OPEN | An unconditional classification is still required. Partial arithmetic or a bound on a hypothetical counterexample does not settle the root. |

The old unary module has 0 textual placeholders and 1 compiler error. The root proof is missing. The placeholder count in commits refers to the owned Lean files. No upstream publishing claim is open.
