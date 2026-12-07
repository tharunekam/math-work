import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace Erdos132.ProjectedGapBound

open Finset
open scoped Classical

/-- Following the endpoint-orientation argument in CollinearRare, code each ordered pair having a fixed absolute gap by its lesser endpoint and
its orientation. The largest point never occurs as a left endpoint. -/
theorem ordered_gap {α : Type*} (A : Finset α) (f : α → ℚ)
    (hfInj : Set.InjOn f (A : Set α)) (d : ℚ) :
    (A.offDiag.filter (fun p => |f p.1 - f p.2| = d)).card ≤ 2 * (A.card - 1) := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨m, hm, hmax⟩ := A.exists_max_image f hA
  let F := A.offDiag.filter (fun p => |f p.1 - f p.2| = d)
  let T := (A.erase m) ×ˢ (Finset.univ : Finset Bool)
  let code (p : α × α) : α × Bool :=
    if f p.1 < f p.2 then (p.1, true) else (p.2, false)
  have data {a b : α} (h : (a,b) ∈ F) :
      a ∈ A ∧ b ∈ A ∧ f a ≠ f b ∧ |f a - f b| = d := by
    obtain ⟨hab, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
    exact ⟨ha, hb, fun he => hne (hfInj ha hb he), hd⟩
  have hcard : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha, hb, hne, _⟩ := data hab
      by_cases h : f a < f b
      · have hm' : a ≠ m := by
          rintro rfl
          exact (not_lt_of_ge (hmax b hb)) h
        have member : (a,true) ∈ T := mem_product.mpr ⟨mem_erase.mpr ⟨hm',ha⟩,mem_univ _⟩
        change code (a,b) ∈ T
        simpa only [code,if_pos h] using member
      · have hm' : b ≠ m := by
          rintro rfl
          exact h (lt_of_le_of_ne (hmax a ha) hne)
        have member : (b,false) ∈ T := mem_product.mpr ⟨mem_erase.mpr ⟨hm',hb⟩,mem_univ _⟩
        change code (a,b) ∈ T
        simpa only [code,if_neg h] using member
    · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
      obtain ⟨ha, hb, hne, hd⟩ := data hab
      obtain ⟨hu, hv, hne', hd'⟩ := data huv
      by_cases h : f a < f b <;> by_cases h' : f u < f v <;> simp [code, h, h'] at he
      · subst u
        rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hd
        rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at hd'
        exact Prod.ext rfl (hfInj hb hv (by linarith))
      · subst v
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hd
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h'))] at hd'
        exact Prod.ext (hfInj ha hu (by linarith)) rfl
  have ht : T.card = (A.card - 1) * 2 := by simp [T, card_erase_of_mem hm]
  change F.card ≤ _
  omega


end Erdos132.ProjectedGapBound

#print axioms Erdos132.ProjectedGapBound.ordered_gap
