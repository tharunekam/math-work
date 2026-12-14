import Mathlib

namespace FleetHelpers.OccupancyRecursivePrecoverageChord

theorem pair_chord (a b c d t : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1 - t) * a + t * b) * ((1 - t) * c + t * d) ≤
      (1 - t) * (a * c) + t * (b * d) := by
  have hn := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  nlinarith only [hn]

noncomputable def loProd (xs : List (ℝ × ℝ)) : ℝ :=
  (xs.map Prod.fst).prod

noncomputable def hiProd (xs : List (ℝ × ℝ)) : ℝ :=
  (xs.map Prod.snd).prod

noncomputable def mixProd (t : ℝ) (xs : List (ℝ × ℝ)) : ℝ :=
  (xs.map fun p => (1 - t) * p.1 + t * p.2).prod

theorem list_chord (xs : List (ℝ × ℝ)) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ p.2) :
    0 ≤ loProd xs ∧ loProd xs ≤ hiProd xs ∧
      mixProd t xs ≤ (1 - t) * loProd xs + t * hiProd xs := by
  induction xs with
  | nil =>
    change 0 ≤ (1 : ℝ) ∧ 1 ≤ 1 ∧ 1 ≤ (1 - t) * 1 + t * 1
    exact ⟨zero_le_one, le_rfl, by linarith⟩
  | cons p xs ih =>
    have hp := h p (by simp)
    have hx : ∀ q ∈ xs, 0 ≤ q.1 ∧ q.1 ≤ q.2 := by
      intro q hq
      exact h q (List.mem_cons_of_mem p hq)
    obtain ⟨hl, hlu, hm⟩ := ih hx
    have hpu : 0 ≤ p.2 := le_trans hp.1 hp.2
    have hmixed : 0 ≤ (1 - t) * p.1 + t * p.2 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hp.1) (mul_nonneg ht hpu)
    change 0 ≤ p.1 * loProd xs ∧ p.1 * loProd xs ≤ p.2 * hiProd xs ∧
      ((1 - t) * p.1 + t * p.2) * mixProd t xs ≤
        (1 - t) * (p.1 * loProd xs) + t * (p.2 * hiProd xs)
    refine ⟨mul_nonneg hp.1 hl, mul_le_mul hp.2 hlu hl hpu, ?_⟩
    calc
      _ ≤ ((1 - t) * p.1 + t * p.2) *
          ((1 - t) * loProd xs + t * hiProd xs) :=
        mul_le_mul_of_nonneg_left hm hmixed
      _ ≤ _ := pair_chord _ _ _ _ t hp.2 hlu ht ht'

theorem rank_four_ratio (q : ℚ) :
    (q - 1) * (q ^ 2 + q + 1) - (q - 2) * (q ^ 2 + 3 * q + 3) =
      -(q ^ 2) + 3 * q + 5 := by
  ring

end FleetHelpers.OccupancyRecursivePrecoverageChord
