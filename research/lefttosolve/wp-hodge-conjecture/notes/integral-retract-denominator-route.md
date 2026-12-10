# Direct integral homology and denominator route (staged)

Source review at donor c7d5c94b44882a3b58e598a0bd22741e3b11eb8c, worker parent 92841e823a4a5a9151914aab881a511c60cea341. The donor already contains a stronger route to **finiteness**, not the numerical binomial bound, than the new carrier-star induction. This avoids the need to formalize the good cover of the Rips carrier, its contraction, a singular-versus-simplicial comparison or a new Mayer–Vietoris proof.

## Mathematical reduction

Use the existing registered-projector ambient retraction `W863ProjectiveRetraction.exists_retraction`: for compact X in HSpace n, a globally smooth R fixes X and maps an open U containing X into X. Regard i : X → HSpace n as the inclusion and r : U → X as the restriction of R. Then r(i(x)) = x as an equality, not merely up to homotopy. The donor compact-neighborhood-retract theorem supplies finite generation over ℤ of ordinary singular homology in every degree. It covers X by finitely many ambient balls contained in U, uses the convex intersections of the balls as a good cover, and embeds H_j(X;ℤ) into the finitely generated integral homology of their union via the retraction. No singular chain templates or projective scheme comparison needed.

The donor's denominator theorem now directly applies to the singular simplicial set of X. For every rational dual-cochain cohomology class α in degree j there are m ∈ ℤ nonzero and an integral dual-cochain cohomology class β whose coefficient-change image is mα. In particular j=2 is available for the Lefschetz (1,1) route, once the appropriate comparison with the registered period model is proved.

At the mathematical level, localization ℤ→ℚ is flat, so H_j(X;ℚ) ≅ ℚ ⊗_ℤ H_j(X;ℤ) and finite generation implies finite rational Betti number. This last base-change identification in the precise W863 rationalHomology definition is NOT formalized by the staged adapter. Neither is the identification of registered periods with analytic cohomology or the divisor realization. No quantitative Betti bound is claimed here.

## Immutable donor source bindings

| Path | Git blob |
|---|---|
| Other/AlgebraicTopology/RetractFiniteHomology.lean | 6d886aa02e8ff1304640786ab5cdd26671217349 |
| Other/AlgebraicTopology/IntegralSingularHomologyFinite.lean | b7045bfe48e6340076507ba25747678389c80ff6 |
| Other/AlgebraicTopology/FiniteGoodCoverHomology.lean | a621e433adae74598595751622e51abbc543ad62 |
| Other/AlgebraicTopology/FiniteGoodCoverNerveHomology.lean | c94b4dba8e059fa178cac0dc7c06260a79f591a1 |
| Other/AlgebraicTopology/SimplicialCochainDenominators.lean | fe9188cf4e293276631313b4ab0a167e6298dad4 |
| Other/AlgebraicTopology/Singular/MayerVietoris.lean | 27036158a53b29bd6a9df53b6931881b62caa3b9 |

Exact relevant endpoints: `AlgebraicTopology.Singular.module_finite_scalarHomology_of_retract`, `SSet.exists_integer_multiple_of_finite_homology`. The Mayer–Vietoris source also contains `singularMayerVietoris_exact_ambient` and `singularMayerVietorisHomologySumIso` for the separate quantitative route.

Worker retraction source: W863ProjectiveRetraction.lean blob 7eeec79b75b5df4e7a25e2fc9f495362427b7574 at the parent above.

## Verification boundary

W863IntegralRetract.lean is staged outside active manifests: two proposed theorems, no native elaboration or axiom audit yet. Donor files were read at the pinned revision; this is source evidence only, not a new kernel receipt. No change to the accepted R2.H2 proof or its checker. The next native check should import the actual pinned donor modules and audit both declarations, then compare rational homology coefficient models if successful. Count zero additional accepted theorems now.
