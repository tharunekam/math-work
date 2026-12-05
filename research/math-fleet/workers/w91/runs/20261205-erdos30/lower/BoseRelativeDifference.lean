import BoseChowlaField
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Complex.Basic

/-! The shifted field units form a relative difference set with forbidden
subgroup given by the image of the units in the base field. -/

namespace W38.BoseRelativeDifference

open W38.BoseChowlaField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def baseUnits (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Additive Fˣ →+ Additive Eˣ :=
  (Units.map (algebraMap F E).toMonoidHom).toAdditive

theorem baseUnits_injective : Function.Injective (baseUnits F E) := by
  intro u v h
  have h' := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) h
  change algebraMap F E ((Additive.toMul u : Fˣ) : F) =
    algebraMap F E ((Additive.toMul v : Fˣ) : F) at h'
  exact Units.ext ((algebraMap F E).injective h')

theorem shifted_sub_ne_base (θ : E) (hθ : θ ∉ Set.range (algebraMap F E))
    {a b : F} (hab : a ≠ b) (u : Additive Fˣ) :
    shifted θ hθ a - shifted θ hθ b ≠ baseUnits F E u := by
  intro he
  have hs := sub_eq_iff_eq_add.mp he
  have h := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) hs
  let c : F := (Additive.toMul u : Fˣ)
  change θ + algebraMap F E a = algebraMap F E c * (θ + algebraMap F E b) at h
  by_cases hc : c = 1
  · rw [hc, map_one, one_mul] at h
    exact hab ((algebraMap F E).injective (add_left_cancel h))
  · apply hθ
    refine ⟨(c*b-a)/(1-c), ?_⟩
    have hn : algebraMap F E (1-c) ≠ 0 :=
      (map_ne_zero (algebraMap F E)).mpr (sub_ne_zero.mpr (Ne.symm hc))
    symm
    rw [map_div₀]
    apply (eq_div_iff hn).mpr
    simp only [map_sub, map_one, map_mul]
    linear_combination h

def difference (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) (p : F × F) :
    Additive Eˣ := shifted θ hθ p.1 - shifted θ hθ p.2

theorem difference_injective_offDiag [Fintype F]
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    Set.InjOn (difference θ hθ) ((Finset.univ : Finset F).offDiag : Set (F × F)) := by
  intro x hx y _ he
  have hs : shifted θ hθ x.1 + shifted θ hθ y.2 =
      shifted θ hθ y.1 + shifted θ hθ x.2 := by
    calc
      _ = difference θ hθ x + (shifted θ hθ x.2 + shifted θ hθ y.2) := by
        unfold difference
        abel
      _ = difference θ hθ y + (shifted θ hθ x.2 + shifted θ hθ y.2) := by rw [he]
      _ = _ := by unfold difference; abel
  have hsid := shifted_range_sidon θ hθ
  rcases hsid _ ⟨x.1,rfl⟩ _ ⟨y.1,rfl⟩ _ ⟨y.2,rfl⟩ _ ⟨x.2,rfl⟩ hs with h | h
  · exact Prod.ext (shifted_injective θ hθ h.1) (shifted_injective θ hθ h.2).symm
  · exact ((Finset.mem_offDiag.mp hx).2.2 (shifted_injective θ hθ h.1)).elim

/-- Every unit outside the embedded base-field units occurs exactly once as a
difference, and each embedded base-field unit is excluded. -/
theorem offDiag_image_eq_compl [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (hsize : Fintype.card E = (Fintype.card F)^2)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    (Finset.univ : Finset F).offDiag.image (difference θ hθ) =
      ((Finset.univ : Finset (Additive Fˣ)).image (baseUnits F E))ᶜ := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_compl.mpr
    intro hbase
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hbase
    exact shifted_sub_ne_base θ hθ (Finset.mem_offDiag.mp hp).2.2 u hu.symm
  · rw [Finset.card_compl, Finset.card_image_of_injective _ baseUnits_injective,
      Finset.card_image_of_injOn (difference_injective_offDiag θ hθ),
      Finset.offDiag_card, Finset.card_univ, Finset.card_univ, Fintype.card_additive,
      Fintype.card_additive, Fintype.card_units, Fintype.card_units, hsize, pow_two]
    have hp : 0 < Fintype.card F := Fintype.card_pos
    have hle : Fintype.card F ≤ Fintype.card F * Fintype.card F := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card F) hp
    omega

set_option maxHeartbeats 600000 in
/-- A faithful complex character on the quadratic unit group has squared
Fourier magnitude exactly the base-field cardinality on the shifted ruler. -/
theorem faithful_character_norm_sq [Fintype F] [Fintype E]
    (hsize : Fintype.card E = (Fintype.card F)^2) (hq : 2 < Fintype.card F)
    (θ : E) (hθ : θ ∉ Set.range (algebraMap F E))
    (χ : AddChar (Additive Eˣ) ℂ) (hχ : Function.Injective χ) :
    ‖∑ x : F, χ (shifted θ hθ x)‖ ^ 2 = (Fintype.card F : ℝ) := by
  classical
  have hex : ∃ u : Additive Fˣ, u ≠ 0 := by
    by_contra! h
    have hs : (Finset.univ : Finset (Additive Fˣ)) ⊆ {0} := by
      intro u _
      exact Finset.mem_singleton.mpr (h u)
    have hc := Finset.card_le_card hs
    rw [Finset.card_univ, Finset.card_singleton, Fintype.card_additive, Fintype.card_units] at hc
    omega
  obtain ⟨u,hu⟩ := hex
  have hxu : χ (baseUnits F E u) ≠ 1 := by
    intro he
    apply hu
    apply baseUnits_injective (E := E)
    apply hχ
    simpa only [map_zero, AddChar.map_zero_eq_one] using he
  have hwhole : χ ≠ 0 := by
    intro he
    apply hxu
    simp only [he, AddChar.zero_apply]
  have hpart : χ.compAddMonoidHom (baseUnits F E) ≠ 0 := by
    intro he
    apply hxu
    exact DFunLike.congr_fun he u
  let H := (Finset.univ : Finset (Additive Fˣ)).image (baseUnits F E)
  have hsumH : ∑ g ∈ H, χ g = 0 := by
    dsimp only [H]
    rw [Finset.sum_image (fun _ _ _ _ he => baseUnits_injective he)]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hpart
  have hsumO : ∑ p ∈ (Finset.univ : Finset F).offDiag, χ (difference θ hθ p) = 0 := by
    calc
      _ = ∑ g ∈ (Finset.univ : Finset F).offDiag.image (difference θ hθ), χ g :=
        (Finset.sum_image (difference_injective_offDiag θ hθ)).symm
      _ = ∑ g ∈ Hᶜ, χ g := by rw [offDiag_image_eq_compl hsize θ hθ]
      _ = 0 := by
        have both := Finset.sum_compl_add_sum H (fun g => χ g)
        rw [hsumH, add_zero, AddChar.sum_eq_zero_iff_ne_zero.mpr hwhole] at both
        exact both
  have hsumD : ∑ p ∈ (Finset.univ : Finset F).diag, χ (difference θ hθ p) =
      (Fintype.card F : ℂ) := by
    calc
      _ = ∑ _p ∈ (Finset.univ : Finset F).diag, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [difference, (Finset.mem_diag.mp hp).2, sub_self, AddChar.map_zero_eq_one]
      _ = _ := by simp [Finset.diag_card]
  let T := ∑ x : F, χ (shifted θ hθ x)
  have he : T * (starRingEnd ℂ) T = (Fintype.card F : ℂ) := by
    calc
      _ = ∑ x : F, ∑ y : F, χ (difference θ hθ (x,y)) := by
        dsimp only [T]
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        simp only [difference, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
      _ = ∑ p ∈ (Finset.univ : Finset F) ×ˢ Finset.univ, χ (difference θ hθ p) :=
        (Finset.sum_product (Finset.univ : Finset F) (Finset.univ : Finset F)
          (fun p : F × F => χ (difference θ hθ p))).symm
      _ = _ := by
        rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
          hsumD, hsumO, add_zero]
  rw [Complex.mul_conj'] at he
  exact_mod_cast he

/-- One fixed Sidon ruler has the required coefficient for every faithful
character. This permits transport along a cyclic group equivalence. -/
theorem exists_sidon_faithful_ruler [Fintype F] [Fintype E]
    (hsize : Fintype.card E = (Fintype.card F)^2) (hq : 2 < Fintype.card F) :
    ∃ S : Finset (Additive Eˣ), IsSidon (S : Set (Additive Eˣ)) ∧
      S.card = Fintype.card F ∧
      ∀ χ : AddChar (Additive Eˣ) ℂ, Function.Injective χ →
        ‖∑ g ∈ S, χ g‖ ^ 2 = (Fintype.card F : ℝ) := by
  classical
  have hlt : Fintype.card F < Fintype.card E := by
    rw [hsize, pow_two]
    have hp : 0 < Fintype.card F := by omega
    have htwo : 1 < Fintype.card F := by omega
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left htwo hp
  have hout : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra! h
    exact (not_le_of_gt hlt) (Fintype.card_le_of_surjective _ h)
  obtain ⟨θ,hθ⟩ := hout
  let S := Finset.univ.image (shifted θ hθ)
  have hS : (S : Set (Additive Eˣ)) = Set.range (shifted θ hθ) := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hS]
    exact shifted_range_sidon θ hθ
  · exact (Finset.card_image_of_injective Finset.univ (shifted_injective θ hθ)).trans
      Finset.card_univ
  · intro χ hχ
    dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ he => shifted_injective θ hθ he)]
    exact faithful_character_norm_sq hsize hq θ hθ χ hχ

end

end W38.BoseRelativeDifference
