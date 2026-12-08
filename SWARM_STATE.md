# Erdős 1052

Problem ID `Erdos1052.erdos_1052`. [Problem statement](https://www.erdosproblems.com/1052). Status IN_PROGRESS.

| Scope | Status | Evidence or remaining obligation |
| --- | --- | --- |
| Previously submitted 2-adic obstruction reduction and its first child | MERGED | W154 signed receipts [43295](https://lefttosolve.com/api/submissions/f636d3d47a087f1b5ab75b6f) and 43296 landed at upstream commit `86a33cde22149a3bad359782c10321d4012affb6`. |
| Unary supplier path cancellation and its four companion public statements | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:16:34Z) | The Dec 5 W154 root lease expired. Takeover is limited to repairing and replaying this one module from `a5ffd72a7c18d48c5b8dc21d4f85d073c4fec8a7`. Owned file `lemmas/UnarySupplierPath.lean`. Earlier checker run 47559751081 failed at line 42. The new owned source rewrites only the exponent sum on the right side of the cancellation identity. Replay pending. |
| Recover a unary chain from its total binary width and endpoint | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:20:00Z) | Prove that among all lists with the same total width and positive start, the endpoint determines the entire list. Owned file `lemmas/UnaryPathRecovery.lean`. |
| Characterize the possible endpoint deficits at a fixed positive width | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:20:00Z) | Prove in `lemmas/UnaryPathRange.lean` that every odd positive deficit below the scale occurs. Together with recovery this gives an exact enumeration for filtering root candidates. |
| Apply the unary path bound with branching vertices and close the odd cofactor cases | OPEN | Only claim a precise sublemma after recording its statement and checking other owners. |
| Exact Erdős 1052 root proof | OPEN | An unconditional classification is still required. Partial arithmetic or a bound on a hypothetical counterexample does not settle the root. |

The old unary module has 0 textual placeholders and 1 compiler error. The root proof is missing. The placeholder count in commits refers to the owned Lean files. No upstream publishing claim is open.
