import PureTranslatedOriginalRow
import OriginalModalVerticalFiber

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- The *same* scalar form and the *same* intercept retain mass and relative
purity on many different actual direction rows. Their defect sets and original
marked measures may all differ. -/
theorem common_translated_original_band {H A K X : Type*}
    [Fintype A] [Nonempty A] [Fintype K] [AddCommGroup K] [DecidableEq K] [Fintype X]
    (D : Finset H) (I : Finset K) (hI : I.Nonempty) (S : H → Finset A)
    (Y outside : H → X → ℝ) (v : A → X → K) {ε : ℝ} (ep : 0 < ε)
    (np : ∀ h ∈ D, ∀ x, 0 ≤ Y h x) (op : ∀ h ∈ D, ∀ x, 0 ≤ outside h x)
    (one : ∀ h ∈ D, (∑ x, Y h x)=1) (loss : ∀ h ∈ D, (∑ x, outside h x) ≤ ε)
    (majority : ∀ h ∈ D, 3*Fintype.card A ≤ 4*(S h).card) :
    let κ := (I.card:ℝ)/Fintype.card K
    let mass (h : H) (t : A × K) := ∑ x, Y h x*bandTriangle I (v t.1 x-t.2)
    let bad (h : H) (t : A × K) := ∑ x, outside h x*bandTriangle I (v t.1 x-t.2)
    ∃ (a : A) (b : K) (B : Finset H), B ⊆ D ∧
      3*κ*(D.card:ℝ)/8 ≤ (B.card:ℝ) ∧
      ∀ h ∈ B, a ∈ S h ∧ κ/4 ≤ mass h (a,b) ∧ bad h (a,b) ≤ 8*ε*mass h (a,b) := by
  classical
  intro κ mass bad
  let J (h : H) := (S h ×ˢ (univ : Finset K)).filter (fun t => κ/4 ≤ mass h t ∧ bad h t ≤ 8*ε*mass h t)
  have row (h : H) (hh : h ∈ D) :
      3*(I.card:ℝ)*Fintype.card A/8 ≤ ((J h).card:ℝ) :=
    pure_translated_original_row I hI (S h) (Y h) (outside h) v ep (np h hh) (op h hh)
      (one h hh) (loss h hh) (majority h hh)
  obtain ⟨t,col⟩ := E138Regularity.OriginalMixedMark.fixed_origin_total_heights D J
  let B := D.filter (fun h => t ∈ J h)
  have bound : (∑ h ∈ D, ((J h).card:ℝ)) ≤
      (Fintype.card A:ℝ)*(Fintype.card K:ℝ)*(B.card:ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_prod] using col :
      (∑ h ∈ D, (J h).card) ≤ Fintype.card A*Fintype.card K*B.card)
  have raw := (sum_le_sum row).trans bound
  simp only [sum_const,nsmul_eq_mul] at raw
  have ap : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have kp : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨t.1,t.2,B,filter_subset _ _,?_,?_⟩
  · apply (le_of_mul_le_mul_left (a := (Fintype.card A:ℝ)*(Fintype.card K:ℝ)) _ (mul_pos ap kp))
    dsimp only [κ]
    calc
      _ = (D.card:ℝ)*(3*(I.card:ℝ)*Fintype.card A/8) := by field_simp; ring
      _ ≤ _ := raw
  · intro h hh
    have m := mem_filter.mp (show t ∈ J h from (mem_filter.mp hh).2)
    exact ⟨(mem_product.mp m.1).1,m.2⟩

end E138Regularity.PhysicalProbeSampling
