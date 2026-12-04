import ForcedZeroMatching

noncomputable section

open scoped BigOperators

namespace ForcedZeroMatching

/-- The cost is zero throughout column zero and one in every other column. -/
def extremalBoard (m n : ℕ) (_ : Fin m) (j : Fin n) : ℝ :=
  if j.val = 0 then 0 else 1

/-- Distinct columns allow at most one zero-cost edge in any matching. -/
theorem extremalBoard_cost_lower {k m n : ℕ} (P : Matching k m n) :
    (k : ℝ) - 1 ≤ cost (extremalBoard m n) P := by
  classical
  unfold cost
  by_cases h : ∃ t : Fin k, (P.2 t).val = 0
  · obtain ⟨i, hi⟩ := h
    have hentry (t : Fin k) :
        extremalBoard m n (P.1 t) (P.2 t) =
          1 - (if t = i then (1 : ℝ) else 0) := by
      by_cases ht : t = i
      · subst t
        simp [extremalBoard, hi]
      · have hcol : (P.2 t).val ≠ 0 := by
          intro ht0
          exact ht (P.2.injective (Fin.ext (ht0.trans hi.symm)))
        simp [extremalBoard, hcol, ht]
    simp_rw [hentry]
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  · have hentry (t : Fin k) : extremalBoard m n (P.1 t) (P.2 t) = 1 :=
      if_neg (fun ht => h ⟨t, ht⟩)
    simp_rw [hentry]
    simp [nsmul_eq_mul] <;> linarith

/-- The board contains exactly `m * (n - 1)` unit-cost entries. -/
theorem extremalBoard_sum {m n : ℕ} (hn : 0 < n) :
    (∑ i : Fin m, ∑ j : Fin n, extremalBoard m n i j) =
      (m : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [Fin.sum_univ_succ, extremalBoard, nsmul_eq_mul]

/-- The board attains equality in the sharp forced-zero estimate in every size. -/
theorem minimum_extremalBoard {k m n : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) :
    minimum k (extremalBoard m n) = (k : ℝ) - 1 := by
  classical
  have hn : 0 < n := by omega
  apply le_antisymm
  · have hw (i : Fin m) (j : Fin n) : 0 ≤ extremalBoard m n i j := by
      unfold extremalBoard
      split <;> norm_num
    have hu := minimum_le_forcedZero hk hkn hnm (extremalBoard m n) hw
      (by simp [extremalBoard])
    rw [extremalBoard_sum hn] at hu
    have hm : 0 < (m : ℝ) :=
      by exact_mod_cast (show 0 < m by omega)
    have hn' : (1 : ℝ) < n :=
      by exact_mod_cast (show 1 < n by omega)
    have hd : (m : ℝ) * ((n : ℝ) - 1) ≠ 0 :=
      ne_of_gt (mul_pos hm (sub_pos.mpr hn'))
    simpa only [div_mul_cancel₀ _ hd] using hu
  · let embed (a : ℕ) (h : k ≤ a) : Fin k ↪ Fin a :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
       fun _ _ he => Fin.ext (congrArg (fun x : Fin a => x.val) he)⟩
    let P : Matching k m n := (embed m (hkn.trans hnm), embed n hkn)
    unfold minimum
    apply le_csInf
    · exact ⟨_, ⟨P, rfl⟩⟩
    · rintro _ ⟨Q, rfl⟩
      exact extremalBoard_cost_lower Q

end ForcedZeroMatching
