

### Recover the product at a branching vertex under a unary path

PROVED(sess-20261208-0423-d839). For a positive child product P, split width b > 0, and unary path of width w, prove that its endpoint E determines P as E / 2^(b+w) + 1. Derive the residue test for a prescribed child factor and exclude branching when the recovered product has no proper factors. [Six checked theorems](lemmas/BranchCofactor.lean) include the level-18 example: at endpoint 26407 the factors 13 and 127 force total width 4; 7 fails the immediate-child test. [Clean compiler and kernel receipt](verification/erdos1052/branch-cofactor.json) at source `e45b0e052d1d`. The uniform bound for this level and the root remain open.
# Erdős 1052

Problem ID `Erdos1052.erdos_1052`. [Problem statement](https://www.erdosproblems.com/1052). Status IN_PROGRESS.

| Scope | Status | Evidence or remaining obligation |
| --- | --- | --- |
| Previously submitted 2-adic obstruction reduction and its first child | MERGED | W154 signed receipts [43295](https://lefttosolve.com/api/submissions/f636d3d47a087f1b5ab75b6f) and 43296 landed at upstream commit `86a33cde22149a3bad359782c10321d4012affb6`. |
| Unary supplier path cancellation and its four companion public statements | PROVED(sess-20261208-0413-e065c6) | The Dec 5 W154 root lease expired. Takeover is limited to repairing and replaying this one module from `a5ffd72a7c18d48c5b8dc21d4f85d073c4fec8a7`. Owned file `lemmas/UnarySupplierPath.lean`. Earlier checker run 47559751081 failed at line 42. The fixed source rewrites only the exponent sum on the right side of the cancellation identity. Pinned Lean 4.33.1 compiled this module, its recovery module and its range module with exit 0. All five named declarations passed the axiom audit. |
| Recover a unary chain from its total binary width and endpoint | PROVED(sess-20261208-0413-e065c6) | With positive start and known width, prove that the endpoint recovers the list. For starts at least two, show that the endpoint also recovers the width. Pinned Lean 4.33.1 compiled the module with exit 0. Owned file `lemmas/UnaryPathRecovery.lean`. |
| Characterize the possible endpoint deficits at a fixed positive width | PROVED(sess-20261208-0413-e065c6) | Pinned Lean 4.33.1 compiled `lemmas/UnaryPathRange.lean` with exit 0. It proves that every odd positive deficit below the scale occurs. A direct enumeration checked every deficit for widths 0 through 14 and all 16,384 paths at starts 2, 3, 7 and 31. |
| Recover the Mersenne terminal as well as the path from any odd endpoint at least three | CLAIMED(sess-20261208-0413-e065c6, 2026-12-08T04:33:30Z) | Prove unique existence of a representation by a start of the form 2^h − 1 with h ≥ 2 and a list of positive binary jump widths. Owned file `lemmas/MersennePathClassification.lean`. |
| Side factors along a path with several branching vertices | PROVED(sess-20261208-0424-f271) | The [seven checked theorems](lemmas/BranchPathGain.lean) give the exact weighted sum of all side contributions, the bound from a marked side child and propagation of the finite cutoff. The [pinned compiler receipt](verification/erdos1052/branch-path-gain.json) records commands, hashes and axiom reports for proof commit `5d927ebeb487b3950b0aadd33e587563987ade19`. |
| Bound the entire reciprocal tail and Euler product after a branching edge | CLAIMED(sess-20261208-0424-f271, 2026-12-08T04:36:00Z) | For a finite continuation starting at p > 1, bound the sum of 1/(v+1) by 2/(p−1) and the product of (v+1)/v by (p+1)/(p−1). Specialize the sum to the one-unit cutoff in W154’s selected-parent search, for arbitrary later side products. Owned file `lemmas/BranchPathTail.lean`. |
| Apply the unary path bound with branching vertices and close the odd cofactor cases | OPEN | Only claim a precise sublemma after recording its statement and checking other owners. |
| Exact Erdős 1052 root proof | OPEN | Prove that the set of unitary perfect numbers is finite. A uniform bound on all possible values of n would suffice. |

The repaired unary, recovery and range modules compiled with zero warnings and zero placeholders. The root proof is missing. The placeholder count in commits refers to the owned Lean files. No upstream publishing claim is open.

Pinned receipt for the three PROVED rows: [50 named axiom reports, full stdout, commands and source digests](verification/erdos1052/unary-path-50.json). The independent native replay used Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Both checker steps exited 0. The assembly includes 39 previously clean declarations from ten related modules.
