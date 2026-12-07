import CliqueDeletion
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos77ProductAlteration

open Finset

variable {α : Type*}

/-- Count pairs consisting of an h-sample and a forbidden t-set it contains. -/
theorem sample_bad_incidence [DecidableEq α] (V : Finset α) (F : Finset (Finset α))
    {t h : ℕ} (ht : t ≤ h) (uniform : ∀ e ∈ F, e ⊆ V ∧ e.card = t) :
    (∑ S ∈ V.powersetCard h, (F.filter (fun e => e ⊆ S)).card) =
      F.card * (V.card - t).choose (h - t) := by
  classical
  calc
    _ = ∑ e ∈ F, ((V.powersetCard h).filter (fun S => e ⊆ S)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V.powersetCard h)
        (t := F) (fun S e => e ⊆ S)
    _ = ∑ _e ∈ F, (V.card-t).choose (h-t) := by
      apply sum_congr rfl
      intro e he
      obtain ⟨esub, ecard⟩ := uniform e he
      rw [card_filter_powersetCard_subset e V h esub (ecard ▸ ht), ecard]
    _ = _ := by simp

/-- Delete at most one point per forbidden t-set in an h-sample. The
strict natural-number comparison is the entire numerical certificate. -/
theorem exists_avoiding_of_sample [DecidableEq α] (V : Finset α) (F : Finset (Finset α))
    {t h m : ℕ} (positive : 0 < t) (ht : t ≤ h) (mh : m ≤ h)
    (uniform : ∀ e ∈ F, e ⊆ V ∧ e.card = t)
    (certificate : F.card * (V.card-t).choose (h-t) < V.card.choose h * (h-m+1)) :
    ∃ S ⊆ V, m ≤ S.card ∧ ∀ e ∈ F, ¬ e ⊆ S := by
  classical
  obtain ⟨X, hX, few⟩ : ∃ X ∈ V.powersetCard h, (F.filter (fun e => e ⊆ X)).card ≤ h-m := by
    by_contra! many
    have total := sum_le_sum (s := V.powersetCard h)
      (f := fun _ => h-m+1) (g := fun X => (F.filter (fun e => e ⊆ X)).card)
      (fun X hX => many X hX)
    rw [sample_bad_incidence V F ht uniform] at total
    have bound : V.card.choose h * (h-m+1) ≤ F.card * (V.card-t).choose (h-t) := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard] using total
    exact certificate.not_ge bound
  let bad := F.filter (fun e => e ⊆ X)
  obtain ⟨S, sX, clean, size⟩ := Erdos77Deletion.exists_subset_avoiding_family X bad (by
    intro e he
    have ec := (uniform e (mem_filter.mp he).1).2
    exact card_pos.mp (ec ▸ positive))
  obtain ⟨XV, cardX⟩ := mem_powersetCard.mp hX
  refine ⟨S, sX.trans XV, ?_, ?_⟩
  · change X.card ≤ S.card + (F.filter (fun e => e ⊆ X)).card at size
    omega
  · intro e he eS
    exact clean e (mem_filter.mpr ⟨he, eS.trans sX⟩) eS

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.sample_bad_incidence
#print axioms Erdos77ProductAlteration.exists_avoiding_of_sample
