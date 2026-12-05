prelude
import FibreMomentCriterion

namespace A401119.SlicePigeonhole

private theorem sum_le_cap (bins : List β) (f : β → Nat) (cap : Nat)
    (h : ∀ y ∈ bins, f y ≤ cap) : (bins.map f).sum ≤ cap * bins.length := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- When S full input slices map into a single output slice, some output
occurs at least S times. An odd S can be rounded up if the fibres are even. -/
theorem even_fibre {α β : Type} [DecidableEq β] (points : List α) (bins : List β)
    (all_bins : ∀ y, y ∈ bins) (distinct_bins : bins.Nodup)
    (f : α → β) (r : Nat) (large : 2*r * bins.length < points.length)
    (even_fibres : ∀ b, ∃ k, points.countP (fun x => decide (f x = b)) = 2*k) :
    ∃ b, 2*r + 2 ≤ points.countP (fun x => decide (f x = b)) := by
  apply Classical.byContradiction
  intro no_big
  let counts := fun b => points.countP (fun x => decide (f x = b))
  have cap (b : β) : counts b ≤ 2*r := by
    have not_big : ¬ 2*r+2 ≤ counts b := fun hb => no_big ⟨b, hb⟩
    obtain ⟨k, hk⟩ := even_fibres b
    change counts b = 2*k at hk
    omega
  have upper := sum_le_cap bins counts (2*r) (fun b _ => cap b)
  have total := FibreMomentCriterion.total_mass points bins all_bins distinct_bins f
  change (bins.map counts).sum = points.length at total
  omega

end A401119.SlicePigeonhole

#print axioms A401119.SlicePigeonhole.even_fibre
