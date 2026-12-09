# Finite residue correction

The source `FiveResidueCorrection.lean` uses the actual quotient-stabilizer surjectivity theorem at pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Native verification is pending.

For a finite Galois support field E/F, take the integral closure B of the normalized complete valuation ring S. The existing theorem `Algebra.isInvariant_of_isGalois S F E B` supplies the invariant-ring hypothesis with `IsIntegralClosure.MulSemiringAction`. The prime ideal Q is the actual maximal ideal of B and P its contraction in S.

An extension of the chosen coefficient action gives a ring automorphism σ of B and an induced residue automorphism β. The identified residue ring S/P = F5 makes β linear over S/P. The theorem `Ideal.Quotient.stabilizerHom_surjective` then supplies an element g in the actual finite group Gal(E/F) whose reduction is the inverse of β. Composing g with σ preserves its action on S and induces the identity on B/Q.

The new source proves this correction directly from the existing Mathlib theorem. It also packages the corrected action as a ring equivalence. The application still requires the actual stable finite support extension, the coefficient-action lift and its induced quotient action. Its choice of finite support field can include the conjugates needed by both generators.

The corrected group elements can have orders larger than five and four. Injectivity of prime-to-five specialization transports the special-fiber relations to their actions on torsion. The global real-multiplication realization and the final Beal comparison remain open.

## Pinned APIs

- `Mathlib/RingTheory/Invariant/Basic.lean` provides `Ideal.Quotient.stabilizerHom_surjective` and `IsFractionRing.stabilizerHom_surjective`.
- `Mathlib/RingTheory/Invariant/Galois.lean` provides `IsIntegralClosure.MulSemiringAction` and `Algebra.isInvariant_of_isGalois`.
- `Mathlib/RingTheory/Ideal/Over.lean` defines the quotient action and its evaluation on representatives.
- `Mathlib/RingTheory/Invariant/Profinite.lean` also provides `Ideal.Quotient.stabilizerHom_surjective_of_profinite` if a compatible infinite construction becomes necessary.

The Lean file contains no proof placeholders or additional axioms. Four named results have explicit axiom-audit commands.

## Actual local and Galois models

`FiveLocalResidueCorrection.lean` constructs the residue automorphism from the local-ring structure through `IsLocalRing.map_ringEquiv_maximalIdeal` and `Ideal.quotientEquiv`.

`FiveGaloisResidueCorrection.lean` instantiates the invariant-ring hypothesis from an actual finite Galois extension and its integral closure. It uses `Algebra.isInvariant_of_isGalois'` and `galRestrict`. The correction is an element of Gal(E/F). Given an initial K-linear lift on E, the resulting corrected lift remains K-linear and agrees with its integral-model action, preserves the prescribed action on the normalized coefficient ring, and induces identity on the residue field.

The current three files have eight explicit axiom-audit commands. All await native compilation. The source-only review during the GitHub quota interval preserved the actual finite Galois group in the output, allowing the subsequent common-open restriction to use a finite-order action.
