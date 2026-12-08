import CubicInverseCore

open scoped BigOperators Pointwise
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

theorem graph_energy_is_weighted_indicator {G : Type*} [Fintype G] [AddCommGroup G]
    (H : Finset G) (φ : G → AddChar G ℂ) :
    graphQuadEnergy H φ =
      𝔼 d : G, 𝔼 x : G, 𝔼 y : G, if φ (x+d)-φ x=φ (y+d)-φ y
        then indicator H x*indicator H (x+d)*indicator H y*indicator H (y+d) else 0 := by
  classical
  unfold graphQuadEnergy
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  apply expect_congr rfl
  intro d _
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  by_cases hx : x ∈ H <;> by_cases hxd : x+d ∈ H <;> by_cases hy : y ∈ H <;>
    by_cases hyd : y+d ∈ H <;> simp [hx,hxd,hy,hyd,indicator]

noncomputable local instance originalPrimeDecidableEq {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

set_option maxHeartbeats 1600000 in
private theorem original_selector_graph_pullback {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p)) (φ : ZMod p → AddChar (ZMod p) ℂ)
    (C : Finset (ZMod p × AddChar (ZMod p) ℂ)) (incl : C ⊆ finiteGraph H φ)
    {η : ℝ} (hpη : 0<η) (size : η^9*(p:ℝ)≤8*C.card)
    (diff : η^72*((C-C).card:ℝ)≤524288*(p:ℝ)) :
    ∃ D ⊆ H, D.Nonempty ∧ IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ
      (fun z => AddChar.zmodAddEquiv.symm (φ z)) ∧ η^1062*p ≤ 3*(2:ℝ)^290*D.card := by
  let A : Finset (ZMod p) := C.image Prod.fst
  have card : C.card=A.card := graph_subset_projection_card H φ C incl
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have cp : 0<(C.card:ℝ) := by linarith only [size,mul_pos (pow_pos hpη 9) pp]
  have cn : C.Nonempty := card_pos.mp (by exact_mod_cast cp)
  have an : A.Nonempty := cn.image _
  have ap : 0<(A.card:ℝ) := by exact_mod_cast an.card_pos
  have aq : 0<(A.card:ℚ≥0) := by exact_mod_cast an.card_pos
  let e : AddChar (ZMod p) ℂ ≃+ ZMod p := AddChar.zmodAddEquiv.symm
  let E : (ZMod p × AddChar (ZMod p) ℂ) ≃+ (ZMod p × ZMod p) :=
    AddEquiv.prodCongr (AddEquiv.refl (ZMod p)) e
  let ψ : ZMod p → ZMod p := fun x => e (φ x)
  have image : C.image E=finiteGraph A ψ := by
    rw [graph_subset_eq_finiteGraph H φ C incl]
    exact finiteGraph_equiv_image e A φ
  have dc : (finiteGraph A ψ-finiteGraph A ψ).card=(C-C).card := by
    rw [←image]
    exact image_sub_card_addEquiv E C C
  let K : ℚ≥0 := ((finiteGraph A ψ-finiteGraph A ψ).card:ℚ≥0)/(A.card:ℚ≥0)
  have small : ((finiteGraph A ψ-finiteGraph A ψ).card:ℚ≥0)≤K*(finiteGraph A ψ).card := by
    rw [finiteGraph_card]
    exact le_of_eq (div_mul_cancel₀ _ aq.ne').symm
  obtain ⟨D,sub,law,remainder⟩ := freiman_restriction_small_difference A an ψ 6 (by decide) K small
  change (A.card:ℚ≥0)≤6*K^13*D.card at remainder
  have rr : (A.card:ℝ)≤6*(K:ℝ)^13*(D.card:ℝ) := nnrat_freiman_mass_to_real A.card D.card K remainder
  have quotient : K*(A.card:ℚ≥0)=((C-C).card:ℚ≥0) := by
    dsimp only [K]
    rw [div_mul_cancel₀ _ aq.ne',dc]
  have qr : (K:ℝ)*(A.card:ℝ)=((C-C).card:ℝ) := nnrat_card_product_to_real A.card (C-C).card K quotient
  have lb : η^1062*(p:ℝ)≤3*(2:ℝ)^290*(D.card:ℝ) :=
    freiman_restriction_mass_bound (p:ℝ) (A.card:ℝ) ((C-C).card:ℝ) (D.card:ℝ) (K:ℝ) η
      ap (Nat.cast_nonneg _) (by positivity) hpη.le (by simpa only [card] using size) diff qr rr
  have dn : D.Nonempty := by
    by_contra no
    have emp : D=∅ := not_nonempty_iff_eq_empty.mp no
    rw [emp,card_empty,Nat.cast_zero,mul_zero] at lb
    exact (not_lt_of_ge lb) (mul_pos (pow_pos hpη _) pp)
  refine ⟨D,?_,dn,law,lb⟩
  intro a ha
  obtain ⟨⟨x,y⟩,mem,eq⟩ := mem_image.mp (sub ha)
  change x=a at eq
  simpa only [eq] using ((mem_finiteGraph H φ x y).mp (incl mem)).1

set_option maxHeartbeats 750000 in
/-- An externally prescribed genuine frequency selector with large graph
energy agrees with its own order-six restriction on an explicit positive
fraction of the original prime line. -/
theorem dense_original_selector_freiman_six {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p))
    (φ : ZMod p → AddChar (ZMod p) ℂ) {η : ℝ} (hpη : 0 < η)
    (hmass : η*(p:ℝ) ≤ H.card) (energy : η^8 ≤ graphQuadEnergy H φ) :
    ∃ D ⊆ H, D.Nonempty ∧ IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ
      (fun z => AddChar.zmodAddEquiv.symm (φ z)) ∧ η^1062*p ≤ 3*(2:ℝ)^290*D.card := by
  obtain ⟨C,incl,size,diff⟩ := frequency_graph_small_difference H φ η hpη
    (by simpa only [ZMod.card] using hmass) energy
  exact original_selector_graph_pullback H φ C incl hpη
    (by simpa only [ZMod.card] using size) (by simpa only [ZMod.card] using diff)

end E138Regularity.PhysicalProbeSampling
