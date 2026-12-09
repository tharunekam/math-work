import FiveClosedRealModule
import FiveTranslationIrreducibility

open Polynomial

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

theorem closed_real_coefficient_degree (p : ℕ) [Fact (Nat.Prime p)] :
    Module.finrank (ZMod p) (closedRealCoefficientRing p) = 2 := by
  have monic : (BealCM.goldenPolynomial (ZMod p)).Monic := by
    unfold BealCM.goldenPolynomial
    monicity!
  rw [(AdjoinRoot.powerBasis' monic).finrank]
  unfold BealCM.goldenPolynomial
  compute_degree!

variable (k : Type*) [Field k] [CharP k 5] [IsAlgClosed k] (p : ℕ)
    [Fact (Nat.Prime p)] [Fact (Irreducible (BealCM.goldenPolynomial (ZMod p)))]

/-- In the inert case the constructed quadratic coefficient algebra is a field.
Its actual torsion module has dimension two once its intrinsic geometric rank is four. -/
theorem closed_real_finrank_two
    [FiniteDimensional (ZMod p) (closedTorsion k p)]
    (geometric_rank : Module.finrank (ZMod p) (closedTorsion k p) = 4) :
    Module.finrank (closedRealCoefficientRing p) (closedTorsion k p) = 2 := by
  have monic : (BealCM.goldenPolynomial (ZMod p)).Monic := by
    unfold BealCM.goldenPolynomial
    monicity!
  have : FiniteDimensional (ZMod p) (closedRealCoefficientRing p) :=
    (AdjoinRoot.powerBasis' monic).finite
  have : FiniteDimensional (closedRealCoefficientRing p) (closedTorsion k p) :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (closedRealCoefficientRing p)
      (closedTorsion k p)
  have dimensions := Module.finrank_mul_finrank
    (ZMod p) (closedRealCoefficientRing p) (closedTorsion k p)
  rw [closed_real_coefficient_degree, geometric_rank] at dimensions
  omega

/-- The two actual local inertia operators have no common invariant line
on the constructed residual module over the inert quadratic coefficient field. -/
theorem closed_real_no_invariant_line (large : 5 < p)
    (i : k) (square : i ^ 2 = -1)
    (W : Submodule (closedRealCoefficientRing p) (closedTorsion k p))
    (dimension : Module.finrank (closedRealCoefficientRing p) W = 1)
    (wild_stable : ∀ v ∈ W, closedRealWildOperator k p v ∈ W)
    (tame_stable : ∀ v ∈ W, closedRealTameOperator k p i square v ∈ W) : False := by
  let T := closedRealWildOperator k p
  let Q := closedRealTameOperator k p i square
  have square_action (v : closedTorsion k p) : Q (Q v) = -v :=
    DFunLike.congr_fun (closed_real_tame_square k p i square) v
  have inverse : Function.LeftInverse (fun v => -Q v) Q := by
    intro v
    rw [square_action, neg_neg]
  have bijective : Function.Bijective Q := ⟨inverse.injective, fun v =>
    ⟨-Q v, by rw [map_neg, square_action, neg_neg]⟩⟩
  let equivalence := LinearEquiv.ofBijective Q bijective
  have norm (v : closedTorsion k p) :
      T (T (T (T v))) + T (T (T v)) + T (T v) + T v + v = 0 :=
    DFunLike.congr_fun (closed_real_wild_norm k p) v
  have reverse (v : closedTorsion k p) : T (equivalence (T v)) = equivalence v :=
    DFunLike.congr_fun (closed_real_operator_reverse k p i square) v
  have five_base : (5 : ZMod p) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 5 p).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 5) divides
    omega
  have five : (5 : closedRealCoefficientRing p) ≠ 0 := by
    intro zero
    apply five_base
    apply (algebraMap (ZMod p) (closedRealCoefficientRing p)).injective
    simpa only [map_ofNat, map_zero] using zero
  have : Nontrivial W :=
    Module.nontrivial_of_finrank_pos (by rw [dimension]; decide)
  obtain ⟨w, nonzero⟩ := exists_ne (0 : W)
  have in_module : (w : closedTorsion k p) ≠ 0 :=
    fun equal => nonzero (Subtype.ext equal)
  obtain ⟨wild_scalar, wild_eigenvector⟩ :=
    exists_smul_eq_of_finrank_eq_one dimension nonzero
      (⟨T w.val, wild_stable _ w.property⟩ : W)
  obtain ⟨tame_scalar, tame_eigenvector⟩ :=
    exists_smul_eq_of_finrank_eq_one dimension nonzero
      (⟨Q w.val, tame_stable _ w.property⟩ : W)
  exact BealCM.five_translation_no_eigenline five T equivalence norm reverse
    in_module wild_scalar tame_scalar
    (congrArg Subtype.val wild_eigenvector).symm
    (congrArg Subtype.val tame_eigenvector).symm

#print axioms closed_real_coefficient_degree
#print axioms closed_real_finrank_two
#print axioms closed_real_no_invariant_line

end
end BealCM.FiveFibre.CommonOpen
