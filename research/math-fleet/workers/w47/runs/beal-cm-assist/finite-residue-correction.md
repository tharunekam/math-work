# Finite residue correction

The source `FiveResidueCorrection.lean` uses the actual quotient-stabilizer surjectivity theorem at pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Native verification is pending.

For a finite Galois support field E/F, take the integral closure B of the normalized complete valuation ring S. The existing theorem `Algebra.isInvariant_of_isGalois S F E B` supplies the invariant-ring hypothesis with `IsIntegralClosure.MulSemiringAction`. The prime ideal Q is the actual maximal ideal of B and P its contraction in S.

An extension of the chosen coefficient action gives a ring automorphism σ of B and an induced residue automorphism β. The identified residue ring S/P = F5 makes β linear over S/P. The theorem `Ideal.Quotient.stabilizerHom_surjective` then supplies an element g in the actual finite group Gal(E/F) whose reduction is the inverse of β. Composing g with σ preserves its action on S and induces the identity on B/Q.

The new source proves this correction directly from the existing Mathlib theorem. It also packages the corrected action as a ring equivalence. The application still requires the actual stable finite support extension, the coefficient-action lift and its induced quotient action. Its choice of finite support field can include the conjugates needed by both generators.

The corrected group elements can have orders larger than five and four. Injectivity of prime-to-five specialization transports the special-fiber relations to their actions on torsion. The abstract residue correction alone makes no claim that the global real multiplication or the final Beal comparison has been completed.

## Pinned APIs

- `Mathlib/RingTheory/Invariant/Basic.lean` provides `Ideal.Quotient.stabilizerHom_surjective` and `IsFractionRing.stabilizerHom_surjective`.
- `Mathlib/RingTheory/Invariant/Galois.lean` provides `IsIntegralClosure.MulSemiringAction` and `Algebra.isInvariant_of_isGalois`.
- `Mathlib/RingTheory/Ideal/Over.lean` defines the quotient action and its evaluation on representatives.
- `Mathlib/RingTheory/Invariant/Profinite.lean` also provides `Ideal.Quotient.stabilizerHom_surjective_of_profinite` if a compatible infinite construction becomes necessary.

The Lean file contains no proof placeholders or additional axioms. Four named results have explicit axiom-audit commands.
