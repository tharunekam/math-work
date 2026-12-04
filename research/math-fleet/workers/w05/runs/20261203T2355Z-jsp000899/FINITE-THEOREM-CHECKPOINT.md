# Checkpoint 7: sharp real-plane cases at sixteen and seventeen sites

## Completed ordinary mathematical results

Every set of **16 or 17 distinct real planar points with no three collinear determines at least eight positive distances**. Regular sixteen- and seventeen-gons attain eight. The proof, independent audit and exact computational certificates are saved in [the finite-cardinality manuscript](ten_core_audit/sixteen_seventeen.md), [root review](ten_core_audit/root_review.md), and [smaller dependency list](ten_core_audit/simplified_dependencies.md).

The two previously missing ten-site patterns have now been reconstructed with exact real coordinates. All 228 reconstructed patterns are inequivalent. Completeness relies explicitly on the **published 228-candidate upper bound** in Szöllősi and Östergård, *Constructions of Maximum Few-Distance Sets in Euclidean Spaces*, Table 9 and Proposition 12, DOI [10.37236/8565](https://doi.org/10.37236/8565). This run independently reconstructs the witnesses and checks their obstructions; it does not repeat that publication's entire enumeration. The self-contained reconstruction package, including the discovery replay and exact coordinate verifier, is in [ten_complete_228](ten_complete_228/proof.md).

The disjoint exclusion counts are **203 perpendicular-bisector patterns, ten exact Gram exclusions, twelve forced-nine-circle patterns, and three forced-pentagon patterns**. The root's direct canonical-word checker and the independent agent audit agree. The square and eight-circle results from checkpoint 6 remain separate results but are unnecessary for this shorter proof. The diameter reduction's thirteen-cycle exception is certified by all 8,190 exact binary-word checks, independently replayed by the root. All downstream prerequisites and their scopes are recorded in the linked reviews.

The field-restricted result has also advanced: every general-position set similar to a subset of **K = Q(sqrt(-3))** satisfies the conjectured distance bound through **29 sites**. The newly completed 26/27 and 28/29 cases have separate exact manifests and independent audits: [26/27 proof](theory/eisenstein-twenty-six.md), [26/27 audit](k26_audit/review.md), [28/29 proof](theory/eisenstein-twenty-eight.md), and [28/29 audit](k28_audit/review.md). The restriction to K is essential to these proofs.

## Actual Lean verification

Three helper files have authentic exit-zero checker receipts against the pinned Lean 4.33.1 / Formal Conjectures / mathlib environment. The first two are the already saved Harborth and pentagon moment identities. The third, [IsoscelesDescent.lean](theory/lean/IsoscelesDescent.lean), checks the rational elliptic-curve substitution and two primitive quartic obstructions. Its [receipt](theory/lean/descent-checker-receipt.json) records source SHA-256, exact command, revisions, standard axioms and output. It does not formalize the full elliptic rank theorem, the geometric cardinality arguments, or the prize target.

The larger bisector-pattern Lean file is being compiled separately. No passing receipt for it or for the full sixteen-site result is claimed in this checkpoint. The ordinary geometric proofs above are not automatically Lean proofs.

## Research limitations and retained dead ends

The new reflected-base analysis and the ternary local-triangle countermodels are research barriers, not solutions. They show why some tempting counting or local arithmetic arguments do not suffice. Their notes and reproducible scripts are retained to prevent repeating those routes. The one-edge perturbation search was interrupted after the independent finite-field search found the missing patterns; it supplies no exhaustive certificate.

The emerging uniform-circle arguments remain under independent review and are excluded from this checkpoint. The worker continues on those arguments and on formalizing valid prerequisites.

## Original target and submission status

**JSP-000899 / Erdos1082.erdos_1082.parts.i remains unsolved.** This is the GLOBAL number of distances, not the already disproved pinned variant. No all-cardinality proof, original-target Lean checker pass, Justin Sun registration, submission PR, upstream merge, or award is claimed. No publisher-ready handoff is created. The original target requires the inequality at every finite cardinality over arbitrary real coordinates.

All work remains on the owned W05 research branch. The fleet control lease and exact target alias guard against duplicating another fleet worker. Before any eventual original-solution publication, repeat the public-claim audit and follow the current Justin Sun rules, which differ from the Left to Solve batch route.
