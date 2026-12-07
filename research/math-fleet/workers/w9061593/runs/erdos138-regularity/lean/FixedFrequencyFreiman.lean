import CubicStructured

/-! A quantitative-linearity consequence of the prime cyclic inverse
of @MattGaiser (Erdős 142). This version preserves an externally
specified Fourier selector, allowing the same map to be used for every
coordinate section of a higher derivative tensor. -/

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators Pointwise
open Classical
variable {p : ℕ} [Fact p.Prime]

/-- A deterministic choice from the heavy spectrum of an actual function. -/
noncomputable def sharedFrequency (η : ℝ) (g : ZMod p → ℝ) : AddChar (ZMod p) ℂ :=
  if test : ∃ χ : AddChar (ZMod p) ℂ,
      η ≤ Complex.normSq (fourierCoeff (fun x => (g x : ℂ)) χ) then test.choose else 0

theorem shared_frequency_heavy {η : ℝ} {g : ZMod p → ℝ}
    (hit : ∃ χ : AddChar (ZMod p) ℂ, η ≤ Complex.normSq (fourierCoeff (fun x => (g x : ℂ)) χ)) :
    η ≤ Complex.normSq (fourierCoeff (fun x => (g x : ℂ)) (sharedFrequency η g)) := by
  simpa only [sharedFrequency,dif_pos hit] using hit.choose_spec

/-- Inverse graph extraction with the character map prescribed in advance.
The actual restriction of this map is a Freiman homomorphism of order six. -/
theorem fixed_frequency_freiman (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : δ^8 ≤ cubicEnergy f)
    (φ : ZMod p → AddChar (ZMod p) ℂ)
    (selector : ∀ h, (∃ χ : AddChar (ZMod p) ℂ, δ^8/2 ≤ Complex.normSq
      (fourierCoeff (fun x => (derivative f h x : ℂ)) χ)) →
      δ^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (derivative f h x : ℂ)) (φ h))) :
    ∃ D : Finset (ZMod p), D.Nonempty ∧ (δ/2)^10000 ≤ density D ∧
      IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ (fun h => AddChar.zmodAddEquiv.symm (φ h)) ∧
      ∀ h ∈ D, δ^8/2 ≤ Complex.normSq (fourierCoeff (fun x => ((f x*f (x+h) : ℝ):ℂ))
        (AddChar.zmodAddEquiv (AddChar.zmodAddEquiv.symm (φ h)))) := by
  classical
  let α := δ^8
  have hα : 0 ≤ α := pow_nonneg hδ.le 8
  obtain ⟨H,hH,hits⟩ := many_derivative_fourier f hf α hα hE
  have hφ (h : ZMod p) (hh : h ∈ H) : α/2 ≤ Complex.normSq
      (fourierCoeff (fun x => (derivative f h x : ℂ)) (φ h)) := selector h (hits h hh)
  have hs : (α / 2) * density H ≤ derivativeSignal f H φ := by
    unfold density derivativeSignal
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    by_cases hh : h ∈ H
    · simpa only [indicator, if_pos hh, mul_one, derivative] using hφ h hh
    · simp [indicator, hh]
  have hsquare : (α / 2) ^ 2 ≤ derivativeSignal f H φ := by
    calc
      (α / 2) ^ 2 = (α / 2) * (α / 2) := pow_two _
      _ ≤ (α / 2) * density H := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ derivativeSignal f H φ := hs
  have hg : (α / 2) ^ 8 ≤ graphQuadEnergy H φ := by
    calc
      (α / 2) ^ 8 = ((α / 2) ^ 2) ^ 4 := by ring
      _ ≤ graphQuadEnergy H φ :=
        derivativeSignal_graph_lower f hf H φ ((α / 2) ^ 2) (sq_nonneg _) hsquare
  have hp' : (0 : ℝ) < Fintype.card (ZMod p) := by exact_mod_cast Fintype.card_pos
  have hmass : (α/2) * (Fintype.card (ZMod p) : ℝ) ≤ H.card := by
    rw [density_eq_card] at hH
    exact (le_div_iff₀ hp').mp hH
  obtain ⟨C,hCH,hsize,hdiff⟩ :=
    frequency_graph_small_difference H φ (α/2) (by dsimp [α]; positivity) hmass hg
  change (δ^8/2)^9 * (Fintype.card (ZMod p):ℝ) ≤ 8*C.card at hsize
  change (δ^8/2)^72 * ((C-C).card:ℝ) ≤ 524288*(Fintype.card (ZMod p):ℝ) at hdiff
  have hcoeff := hφ
  simp only [ZMod.card] at hsize hdiff
  let η : ℝ := δ ^ 8 / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCgraph : C ⊆ finiteGraph H φ := hCH
  let A : Finset (ZMod p) := C.image Prod.fst
  have hcard : C.card = A.card := graph_subset_projection_card H φ C hCgraph
  have hCr : 0 < (C.card : ℝ) := by
    have hpos : 0 < (δ ^ 8 / 2) ^ 9 * (p : ℝ) := by positivity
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
  have hraw : (δ ^ 8 / 2) ^ 1062 * (p : ℝ) ≤ 3 * (2 : ℝ) ^ 290 * (D.card : ℝ) :=
    freiman_restriction_mass_bound (p : ℝ) (A.card : ℝ) ((C - C).card : ℝ) (D.card : ℝ)
      (K : ℝ) (δ ^ 8 / 2) hAr (Nat.cast_nonneg _) (by positivity) hη.le
      (by simpa only [hcard, ZMod.card] using hsize)
      (by simpa only [ZMod.card] using hdiff) hquot hmassR
  have hden := freiman_density_from_cubic_mass δ (p : ℝ) (D.card : ℝ) hδ hδ1 hp
    (Nat.cast_nonneg _) hraw
  have hDr : 0 < (D.card : ℝ) := lt_of_lt_of_le
    (mul_pos (pow_pos (div_pos hδ (by norm_num)) 10000) hp) ((le_div_iff₀ hp).mp hden)
  have hD : D.Nonempty := card_pos.mp (by exact_mod_cast hDr)
  refine ⟨D, hD, by simpa only [density_eq_card, ZMod.card] using hden, hFreiman, ?_⟩
  intro h hh
  have hAH : A ⊆ H := by
    intro a ha
    obtain ⟨⟨x, y⟩, hxy, he⟩ := mem_image.mp ha
    have hx := ((mem_finiteGraph H φ x y).mp (hCgraph hxy)).1
    change x = a at he
    simpa only [he] using hx
  have he : (AddChar.zmodAddEquiv (ξ h) : AddChar (ZMod p) ℂ) = φ h := by
    exact (AddChar.zmodAddEquiv : ZMod p ≃+ AddChar (ZMod p) ℂ).apply_symm_apply _
  rw [he]
  simpa only [derivative] using hcoeff h (hAH (hDA hh))

end E138Regularity.Higher
