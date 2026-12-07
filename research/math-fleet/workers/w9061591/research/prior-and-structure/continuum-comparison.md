# Existing continuum construction and the registered whole theorem

The registered theorem is in `statements/wpc-yang-mills-existence-and-mass-gap.lean`, Git blob `e09f8f87ac691242657e428415b95ca93cdd358d`. It quantifies over compact matrix gauge groups with simple Lie algebra. For each group the same Wilson family, increasing volume order and reconstructed hierarchy must satisfy the continuum and spectral conditions.

## What the November construction supplies

The published comparator `YangMills.jointExistence` produces a Maxwell reference and a Wilson construction realizing it. Its solution proves the continuum assertions for a common hierarchy. Its authors explicitly reserve mass-gap and uniqueness claims. The comparator and its original authors should be credited wherever its results are used. [Comparator statement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Challenge.lean) · [Proof](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean) · [Authors’ scope](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/README.md)

| Registered obligation | Input or limitation in the November declaration |
| --- | --- |
| Wilson family and regularity | `Wilson.Construction.Realizes` contains a `WilsonTrajectory` for the same family. Transport requires the canonical running coupling, continuity, gauge invariance and finite stencil fields with their exact types. |
| One increasing volume order | The comparator refines every strictly increasing sequence. Taking the identity sequence selects a common subsequence and its hierarchy. |
| Smeared correlations and reconstruction | `Wilson.ContinuumLimit.smeared` and `.reconstruction` provide the corresponding public records in the external namespace. |
| Operator-product expansion and trace | `.ope` and `.trace` refer to the selected hierarchy, so the reconstruction and trace inputs agree on the vacuum sector. |
| Curvature degrees of freedom | The external `.fieldSpace` and `.ultraviolet` supply corresponding field-table and Maxwell-limit structures. A transfer must construct the canonical graded linear equivalences and verify its admissible polynomials. |
| Stress-tensor Ward identities | `.ward` supplies stress-tensor laws on the same hierarchy. A transfer must project the exact canonical integral, derivative, centered trace and unit-field equations. |
| Positive finite mass gap | The external continuum record contains no positive lower bound for the positive time spectrum. A separate infrared estimate remains essential. |

The external proof uses Lean 4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The canonical repository uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The registered structures are separately defined types, and the canonical checkout does not import the external proof. A transfer therefore requires a proved correspondence or a port, plus normal checking on the canonical toolchain. [Continuum record](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean) · [Verification configuration](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/ComparatorChallenges/Existence.json)

## Finite lattice structure

`WilsonGaugeCovariance.lean` treats exactly the link action that occurs in the canonical `WilsonRegularity.invariant`. The two intermediate endpoint transformations cancel around a plaquette, leaving conjugation by the transformation at its origin. Cyclicity of matrix trace then implies invariance of the Wilson energy. Together with the canonical insertion invariance this preserves the unnormalized weighted product at every finite lattice spacing and volume. The scope here is pointwise finite-lattice algebra. Transport of product Haar measure and continuum infrared estimates require additional proofs.

The source is submitted for native replay on the pinned toolchain. The file includes no new hypothesis about the spectral gap.
