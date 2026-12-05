import BSDResearch.FermatOne
import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch.CM32

open WeierstrassCurve
noncomputable section

/-- The minimal equation with LMFDB label 32.a3. -/
def curve : Affine ℚ := ⟨0, 0, 0, -1, 0⟩

instance : curve.IsElliptic := by
  rw [isElliptic_iff]
  norm_num [curve, Δ, b₂, b₄, b₆, b₈]

/-- The classical point-to-triangle correspondence, using Daniel Veljjanoski's
formalization of Fermat's descent for the unit area. -/
theorem affine_coordinates {x y : ℚ} (h : curve.Equation x y) :
    y = 0 ∧ (x = -1 ∨ x = 0 ∨ x = 1) := by
  have he : y^2 = x^3-x := by
    simpa [Affine.equation_iff, curve, sub_eq_add_neg] using h
  have hy : y = 0 := by
    by_contra hn
    apply CongruentNumberOneProof.not_congruentNumber_one
    refine ⟨(x^2-1)/y, (2*x)/y, (x^2+1)/y, ?_, ?_⟩
    · field_simp [hn] <;> ring
    · change (1 : ℚ) = (2 : ℚ)⁻¹ * ((x^2-1)/y) * ((2*x)/y)
      field_simp [hn] <;> nlinarith [he]
  refine ⟨hy, ?_⟩
  have hzero : x * (x-1) * (x+1) = 0 := by rw [hy] at he; nlinarith
  rcases mul_eq_zero.mp hzero with ha | hb
  · rcases mul_eq_zero.mp ha with hx | hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (by linarith)

private def minusPoint : curve.Point := .mk (x := -1) (y := 0) (by norm_num [Affine.equation_iff, curve])
private def middlePoint : curve.Point := .mk (x := 0) (y := 0) (by norm_num [Affine.equation_iff, curve])
private def plusPoint : curve.Point := .mk (x := 1) (y := 0) (by norm_num [Affine.equation_iff, curve])

private def listed : Finset curve.Point := {0, minusPoint, middlePoint, plusPoint}

private theorem covers (P : curve.Point) : P ∈ listed := by
  cases P with
  | zero => simp [listed]
  | some x y h =>
    obtain ⟨rfl, hx⟩ := affine_coordinates h.1
    rcases hx with rfl | rfl | rfl <;>
      simp [listed, minusPoint, middlePoint, plusPoint, Affine.Point.mk]

private noncomputable instance : Fintype curve.Point := ⟨listed, covers⟩

theorem rational_point_card : Nat.card curve.Point = 4 := by
  rw [Nat.card_eq_fintype_card]
  change listed.card = 4
  norm_num [listed, minusPoint, middlePoint, plusPoint, Affine.Point.mk, Finset.card_insert_of_notMem]

theorem rational_torsion_card : Nat.card (AddCommGroup.torsion curve.Point) = 4 := by
  let e : AddCommGroup.torsion curve.Point ≃ curve.Point :=
    Equiv.subtypeUnivEquiv (fun P ↦ isOfFinAddOrder_of_finite P)
  exact (Nat.card_congr e).trans rational_point_card

theorem rational_rank_zero : Module.finrank ℤ curve.Point = 0 := by
  apply Module.finrank_eq_zero_of_not_faithfulSMul
  intro h
  have hinj : Function.Injective (fun n : ℤ ↦ fun P : curve.Point ↦ n • P) :=
    fun _ _ e ↦ h.eq_of_smul_eq_smul (fun P ↦ congrFun e P)
  letI : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

theorem registered_regulator_rank_zero (P : Fin (Module.finrank ℤ curve.Point) → curve.Point) :
    OMA.S_wp_birch_and_swinnerton_dyer_conjecture.regulator P = 1 := by
  haveI : IsEmpty (Fin (Module.finrank ℤ curve.Point)) := by
    rw [rational_rank_zero]
    infer_instance
  simp [OMA.S_wp_birch_and_swinnerton_dyer_conjecture.regulator]

end
end BSDResearch.CM32

#print axioms BSDResearch.CM32.affine_coordinates
#print axioms BSDResearch.CM32.rational_point_card
#print axioms BSDResearch.CM32.rational_torsion_card
#print axioms BSDResearch.CM32.rational_rank_zero
#print axioms BSDResearch.CM32.registered_regulator_rank_zero
