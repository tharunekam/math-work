# Matching queue identities and two physical disk results

Wästlund's matching integral equals the endpoint of his triangular recurrence in the catalog disk. The complete Lean proof of this published identity is preserved in [H1 reproduction instructions](h1-preflight/REPRODUCE_H1.md). The checks below extend that work toward zero-freeness.

| Commit and actual Lean 4.33.1 job | Result | Raw receipt |
| --- | --- | --- |
| c60dfab1468326ea2e90171725566f110299cbb4, run 47334243027, job 145045408602 | The physical integral is nonzero at rank four for every pair of feasible dimensions throughout the catalog disk, and for the six-by-six board throughout that disk. The same run proves the dimension-sorted evaluator formulation of the all-rank question. It imports the archived standalone H1 source. | [Receipt](bundled-sorted-physical-ranks-lean-receipt.json) |
| 0ef540549a5f72cc93fce588c8a04f105f407e83, run 47334589098, job 145046607907 | The actual triangular evaluator equals the queue endpoint at every feasible rank on the catalog disk. Its explicit nonnegative, unit-mass list of holding products has length at most twice the rank minus one. The terminal list is nonzero on the closed normalized subdisk of radius one over four times the rank. | [Receipt](queue-subdisk-paths-lean-receipt.json) |
| d69381513b67ef8889fbbae38e18051b6475bc1d, run 47334989330, job 145047955774 | Finite positive holding products can be retuned about any real parameter below one. Strict separation of the elementary powers certifies a nonzero weighted sum. | [Receipt](tilted-sector-certificate-lean-receipt.json) |

The first line contributes a physical integral identity and nonvanishing proof on top of the finite-rank algebraic analyses. The disk conclusion at rank four was previously known from Machina and King Street Labs. The actual package uses the same corollary proofs as the modular chain, with its first H1 import replaced by the verified standalone copy. The universal zero-free statement in every dimension and rank is open. These are research-repository checks.

The canonical modular finite-rank corollaries subsequently passed in run 47334071291, job 145044820213, on a6a6a89422f6dc05251ad18818bf93e3da88f7f6. The run compiled 112 modules and audited 420 declarations. Its [raw receipt](physical-rank-results-lean-receipt.json) has SHA-256 876621475d9134dd1ce777b5604d575570daaae2e245db1853531ba06dc3a792. This run includes the original 97-module H1 source chain as imports.
