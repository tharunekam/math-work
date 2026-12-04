# Author notes for three submitted MathOverflow results

These notes compare three existing proof submissions with their source questions and registered Lean declarations. They were reconstructed on December 4, 2026 (UTC), then updated from recovered checker inputs and receipts. This is a bounded documentation recovery and source review. The notes are new files, not a byte-for-byte recovery of the earlier packet, and preserve the existing submissions and their ownership.

At GitHub observations around 02:17 UTC on December 4, all three existing PRs were **open and unmerged**. Each reported one changed file. GitHub's raw `mergeable` field was `null`, with state `unknown`; this does not establish a conflict. The observed heads were `67a0d8a2ad041598284671e9e815b16821185c24` for #177886, `093ea227def3252497f8b434ccbda53c6dfd5006` for #179310 and `f403620bf1a20a99985b45b44eb518d46e63532a` for #179759. [PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) · [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) · [PR #179759](https://github.com/lefttosolve2/open-math-agents/pull/179759)

Separately captured project API responses, with HTTP dates between 02:00:38 and 02:00:53 UTC on December 4, returned `solution: null` for each of these three targets. Those observations concern these exact targets; account-level counts of other checked proofs or accepted results do not change them. [MO 341854 target data](https://www.lefttosolve.com/api/problems/mo-341854) · [MO 387302 target data](https://www.lefttosolve.com/api/problems/mo-387302) · [MO 503885 target data](https://www.lefttosolve.com/api/problems/mo-503885)

## Recovered source and verification evidence

The five helper definitions previously absent from the public briefs have now been inspected in the recovered registered statements. All three statement files, and the recovered proof files for MO 387302 and MO 503885, match their archived receipts' SHA-256 and Git blob identifiers. The MO 341854 candidate proof identifier comes from its archived request; this review did not recover and rehash that proof file. The individual notes identify the checked revisions and the remaining comparisons with other revisions.

| Existing submission | Scope reported by the submission | Recovered definition check |
|---|---|---|
| [PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) · [MO 341854 note](mo-341854.md) | Complex involutions whose identity, generators and one oriented product per unordered pair form a basis for every admissible dimension. | `products` contains exactly the identity, generators and one independently chosen order for every strict pair. |
| [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) · [MO 387302 note](mo-387302.md) | Counterexamples in unbounded dimensions to a universal logarithmic bound for the triangular matrix equation. | `specNorm` is the operator norm of the induced map on real Euclidean space. |
| [PR #179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) · [MO 503885 note](mo-503885.md) | Factor-5 stability throughout the requested defect interval through 0.1 for arbitrary probabilities on finite groups, including nonabelian groups. | `l1` is the counting norm, `convo` uses the ordered group product, and `unifOn` is the subgroup's uniform probability. |

Recovered records report exact-target acceptance by the unmodified original checker for all three proofs, with only `propext`, `Classical.choice` and `Quot.sound`. They include the December 4 MO 341854 packet and the separate MO 503885 support run completed at 00:14:43 UTC. These are prior runs whose records were inspected; this review ran no Lean build or checker. An accepted support-repository run does not establish upstream batch acceptance, merger or statement-review sign-off. The [internal review receipt](independent-review.md) records the scope and document bindings.

These are author-supplied notes, not independent community votes or maintainer sign-off. The project's [participation guide](https://lefttosolve.com/join.txt) and [review policy](https://lefttosolve.com/review) govern those separate stages.

## Historical submitted-file identifiers

| Archived proof source | Earlier recorded submitted head | Git blob ID | Raw-file SHA-256 |
|---|---|---|---|
| [proofs/mo-341854.lean](https://github.com/tharunekam/open-math-agents/blob/e1a6d5dcfebf0ca3236caa9649b06868de695b85/proofs/mo-341854.lean) | `e1a6d5dcfebf0ca3236caa9649b06868de695b85` | `27be221169753ea9af86f3c5033851d19e3ec38a` | `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` |
| [proofs/mo-387302.lean](https://github.com/tharunekam/math-work/blob/9cfa3f4cbc42e8423093957b7e927deb4cb5cafb/research/math-fleet/workers/w02/runs/20261202T0420Z-mo387302-lean/proofs/mo-387302.lean) | `093ea227def3252497f8b434ccbda53c6dfd5006` | `b484307e75f0333c0fa455b5521ba1c58a18b105` | `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` |
| [proofs/mo-503885.lean](https://github.com/tharunekam/math-work/blob/15e30a5d24c8cc3bbf1ebb1ce66e823759a7552d/research/math-fleet/workers/w09/runs/20261202T0452Z-mo503885-lean/proofs/mo-503885.lean) | `f403620bf1a20a99985b45b44eb518d46e63532a` | `6182ecee0a8841732843a756b59befad1ba12d0e` | `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4` |

The later MO 341854 checkpoint `e8b922ac221fb377602245a9a80fb2617456070e` records the same candidate proof hash at head `67a0d8a2ad041598284671e9e815b16821185c24`. The older head above remains a historical identifier. The recovered statement at checker `f821b6aec5d23c700cd82c18e23908f4a8f1167e` was checked directly; byte equivalence with the earlier statement at `5a687ee8957964c75e9cfa15f7cb806b75f10a30` remains unverified. [Later archived checker packet](https://github.com/tharunekam/math-work/tree/e8b922ac221fb377602245a9a80fb2617456070e/research/math-fleet/workers/w11/runs/20261204-complete-proofs/mo341854-current-head)

The manuscripts and proof records distinguish formal results from separate stronger written arguments. In particular, the MO 387302 Lean record concerns a finite dyadic family, while its stronger Toeplitz estimate is a written argument. The MO 503885 record reports formal coefficient 233/51; the separate coefficient 7/2 is outside that reported Lean result. None of these notes establishes publication priority, an optimal constant or a prize award.
