import Mathlib.SetTheory.Cardinal.Ordinal

/-! The countable ordinal sum of a sequence cofinal below an additively principal ordinal. -/

namespace OrdinalRay

open Ordinal Cardinal
open scoped Cardinal

universe u

/-- The ordinal sum of the first n terms, in their given order. -/
def ordinal_prefix_sum (f : ℕ → Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => 0
  | n + 1 => ordinal_prefix_sum f n + f n

/-- Any countable sequence cofinal below an additively principal nonzero
ordinal has that exact ordinal as its sum, regardless of the order of the terms. -/
theorem countable_sum_of_cofinal_principal (β : Ordinal.{u}) (hb : 0 < β)
    (closed : Ordinal.IsPrincipal (· + ·) β) (f : ℕ → Ordinal.{u})
    (below : ∀ n, f n < β) (cofinal : ∀ a < β, ∃ n, a < f n) :
    (⨆ n, ordinal_prefix_sum f n) = β := by
  have small (n : ℕ) : ordinal_prefix_sum f n < β := by
    induction n with
    | zero => exact hb
    | succ n ih => exact closed ih (below n)
  have bounded : BddAbove (Set.range (ordinal_prefix_sum f)) := ⟨β, fun _ ⟨n, e⟩ => e ▸ (small n).le⟩
  refine le_antisymm (ciSup_le fun n => (small n).le) (le_of_not_gt ?_)
  intro h
  obtain ⟨n, greater⟩ := cofinal _ h
  have term : f n ≤ ordinal_prefix_sum f (n + 1) :=
    le_add_of_nonneg_left (show 0 ≤ ordinal_prefix_sum f n from bot_le)
  exact greater.not_ge (term.trans (le_ciSup bounded (n + 1)))

/-- Countably many ordinal blocks of cardinalities unbounded below κ have total
order type exactly κ.ord. The individual blocks need not be initial ordinals. -/
theorem countable_sum_of_cofinal_cardinals (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
    (f : ℕ → Ordinal.{u}) (below : ∀ n, (f n).card < κ)
    (cofinal : ∀ c < κ, ∃ n, c < (f n).card) :
    (⨆ n, ordinal_prefix_sum f n) = κ.ord := by
  have pos : 0 < κ.ord := by
    apply Ordinal.omega0_pos.trans_le
    simpa only [← Cardinal.ord_aleph0] using (Cardinal.ord_le_ord.mpr inf)
  apply countable_sum_of_cofinal_principal κ.ord pos (Ordinal.isPrincipal_add_ord inf) f
    (fun n => Cardinal.lt_ord.mpr (below n))
  intro a ha
  obtain ⟨n, larger⟩ := cofinal a.card (Cardinal.lt_ord.mp ha)
  exact ⟨n, (Cardinal.lt_ord.mpr larger).trans_le (Cardinal.ord_le.mpr le_rfl)⟩

end OrdinalRay

#print axioms OrdinalRay.countable_sum_of_cofinal_principal
#print axioms OrdinalRay.countable_sum_of_cofinal_cardinals
