import E128SessionB74a.GPath.Capacity

noncomputable section

namespace E128SessionB74a.GPath

private theorem sum_map_le_sum_weighted_choice {α : Type*} (l : List α)
    (f g : α → ℝ) :
    (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil =>
      intro _
      simp
  | cons a l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun b hb =>
        h b (by simp [hb]))

/-- A positive finite weighted average bounds at least one of its values. -/
theorem positive_weighted_choice {α : Type*} (l : List α)
    (weight : α → ℕ) (value : α → ℝ) (den : ℕ) (bound : ℝ)
    (hden : 0 < den) (hsum : (l.map weight).sum = den)
    (hweight : ∀ a ∈ l, 0 < weight a)
    (hbound : (l.map (fun a => (weight a : ℝ) * value a)).sum ≤
      (den : ℝ) * bound) :
    ∃ a ∈ l, value a ≤ bound := by
  classical
  by_cases hex : ∃ a ∈ l, value a ≤ bound
  · exact hex
  · have hlt : ∀ a ∈ l, bound < value a := by
      intro a ha
      exact lt_of_not_ge (fun h => hex ⟨a, ha, h⟩)
    have hne : l ≠ [] := by
      intro hnil
      have hz : den = 0 := by
        simpa only [hnil, List.map_nil, List.sum_nil] using hsum.symm
      exact (Nat.ne_of_gt hden) hz
    have hscale_all (xs : List α) :
        (xs.map (fun a => (weight a : ℝ) * bound)).sum =
          ((xs.map weight).sum : ℝ) * bound := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
          exact congrArg ((weight a : ℝ) * bound + ·) ih
    have hscale : (l.map (fun a => (weight a : ℝ) * bound)).sum =
        (den : ℝ) * bound := by
      simpa only [hsum] using hscale_all l
    have hstrict : (l.map (fun a => (weight a : ℝ) * bound)).sum <
        (l.map (fun a => (weight a : ℝ) * value a)).sum := by
      cases l with
      | nil => exact (hne rfl).elim
      | cons a t =>
          simp only [List.map_cons, List.sum_cons]
          apply add_lt_add_of_lt_of_le
          · exact mul_lt_mul_of_pos_left (hlt a (by simp))
              (Nat.cast_pos.mpr (hweight a (by simp)))
          · apply sum_map_le_sum_weighted_choice
            intro b hb
            exact le_of_lt (mul_lt_mul_of_pos_left
              (hlt b (by simp [hb]))
              (Nat.cast_pos.mpr (hweight b (by simp [hb]))))
    exact False.elim (not_lt_of_ge hbound (hscale ▸ hstrict))

end E128SessionB74a.GPath
