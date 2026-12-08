import CubicStructured

/-! Restricting a previously selected set of heavy derivative coefficients.
The graph estimates and the explicit quantitative Freiman restriction are
from @MattGaiser's prime-cyclic cubic inverse formalization. -/

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators Pointwise
open Classical
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 12000000 in
/-- An arbitrary previously retained fiber H can be trimmed without losing
the chosen character graph. The lower bound is in terms of its current
OMA.AP4Counting.density and coefficient floor, and the returned domain is contained in H. -/
theorem trim_heavy_frequency_fiber (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (H : Finset (ZMod p)) (φ : ZMod p → AddChar (ZMod p) ℂ)
    (η : ℝ) (pos : 0 < η) (dense : η ≤ OMA.AP4Counting.density H)
    (heavy : ∀ h ∈ H, η ≤ Complex.normSq (fourierCoeff (fun x => (derivative f h x : ℂ)) (φ h))) :
    ∃ D ⊆ H, IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ
        (fun h => AddChar.zmodAddEquiv.symm (φ h)) ∧
      η^1062*(p:ℝ) ≤ 3*(2:ℝ)^290*(D.card:ℝ) := by
  classical
  letI : DecidableEq (ZMod p) := Classical.decEq _
  have hs : η*OMA.AP4Counting.density H ≤ derivativeSignal f H φ := by
    unfold OMA.AP4Counting.density derivativeSignal
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    by_cases hh : h ∈ H
    · simpa only [indicator,if_pos hh,mul_one,derivative] using heavy h hh
    · simp [indicator,hh]
  have signal : η^2 ≤ derivativeSignal f H φ :=
    (show η^2 ≤ η*OMA.AP4Counting.density H by rw [pow_two]; exact mul_le_mul_of_nonneg_left dense pos.le).trans hs
  have energy : η^8 ≤ graphQuadEnergy H φ := by
    calc
      _ = (η^2)^4 := by ring
      _ ≤ _ := derivativeSignal_graph_lower f hf H φ (η^2) (sq_nonneg _) signal
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (0:ℝ) < Fintype.card (ZMod p) := by simpa only [ZMod.card] using hp
  have mass : η*(Fintype.card (ZMod p):ℝ) ≤ H.card := by
    rw [density_eq_card] at dense
    exact (le_div_iff₀ hp').mp dense
  obtain ⟨C,hCH,hsize,hdiff⟩ := frequency_graph_small_difference H φ η pos mass energy
  simp only [ZMod.card] at hsize hdiff
  have hη : 0 < η := pos
  have hCgraph : C ⊆ finiteGraph H φ := hCH
  let A : Finset (ZMod p) := C.image Prod.fst
  have hcard : C.card = A.card := graph_subset_projection_card H φ C hCgraph
  have hCr : 0 < (C.card : ℝ) := by
    have hpos : 0 < η ^ 9 * (p : ℝ) := by positivity
    linarith only [hsize, hpos]
  have hC : C.Nonempty := card_pos.mp (by exact_mod_cast hCr)
  have hA : A.Nonempty := hC.image _
  have hAr : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAn : 0 < (A.card : ℚ≥0) := by exact_mod_cast hA.card_pos
  let e : AddChar (ZMod p) ℂ ≃+ ZMod p := AddChar.zmodAddEquiv.symm
  let E : (ZMod p × AddChar (ZMod p) ℂ) ≃+ (ZMod p × ZMod p) :=
    AddEquiv.prodCongr (AddEquiv.refl (ZMod p)) e
  let ξ : ZMod p → ZMod p := fun h => e (φ h)
  have himage : C.image E = finiteGraph A ξ := by
    rw [graph_subset_eq_finiteGraph H φ C hCgraph]
    exact finiteGraph_equiv_image e A φ
  have hdc : (finiteGraph A ξ - finiteGraph A ξ).card = (C - C).card := by
    rw [← himage]
    exact image_sub_card_addEquiv E C C
  let K : ℚ≥0 := ((finiteGraph A ξ - finiteGraph A ξ).card : ℚ≥0) / (A.card : ℚ≥0)
  have hsmall : ((finiteGraph A ξ - finiteGraph A ξ).card : ℚ≥0) ≤
      K * (finiteGraph A ξ).card := by
    rw [finiteGraph_card]
    exact le_of_eq (div_mul_cancel₀ _ (ne_of_gt hAn)).symm
  obtain ⟨D, hDA, hFreiman, hmass⟩ :=
    freiman_restriction_small_difference A hA ξ 6 (by decide) K hsmall
  change (A.card : ℚ≥0) ≤ 6 * K ^ 13 * D.card at hmass
  have hmassR : (A.card : ℝ) ≤ 6 * (K : ℝ) ^ 13 * (D.card : ℝ) :=
    nnrat_freiman_mass_to_real A.card D.card K hmass
  have hquotN : K * (A.card : ℚ≥0) = ((C - C).card : ℚ≥0) := by
    dsimp [K]
    rw [div_mul_cancel₀ _ (ne_of_gt hAn), hdc]
  have hquot : (K : ℝ) * (A.card : ℝ) = ((C - C).card : ℝ) :=
    nnrat_card_product_to_real A.card (C - C).card K hquotN
  have hraw : η ^ 1062 * (p : ℝ) ≤ 3 * (2 : ℝ) ^ 290 * (D.card : ℝ) :=
    freiman_restriction_mass_bound (p : ℝ) (A.card : ℝ) ((C - C).card : ℝ) (D.card : ℝ)
      (K : ℝ) η hAr (Nat.cast_nonneg _) (by positivity) hη.le
      (by simpa only [hcard, ZMod.card] using hsize)
      (by simpa only [ZMod.card] using hdiff) hquot hmassR
  have hAH : A ⊆ H := by
    intro a ha
    obtain ⟨⟨x, y⟩, hxy, he⟩ := mem_image.mp ha
    have hx := ((mem_finiteGraph H φ x y).mp (hCgraph hxy)).1
    change x = a at he
    simpa only [he] using hx
  exact ⟨D,fun h hh => hAH (hDA hh),hFreiman,hraw⟩

end E138Regularity.Higher
