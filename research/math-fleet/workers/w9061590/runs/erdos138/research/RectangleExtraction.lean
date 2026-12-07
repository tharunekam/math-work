import Rectangle

namespace Erdos138Rectangle

open Finset

noncomputable section

def monoScore {P : ℕ} (k : ℕ) (f : ZMod P → ℝ) (x r : ZMod P) : ℝ :=
  (∏ j : Fin k, f (x + (j.val : ZMod P) * r)) +
    ∏ j : Fin k, (1 - f (x + (j.val : ZMod P) * r))

private theorem positive_term {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra! none
  exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => none i)) h

/-- A positive weighted monochromatic count on the rectangle supplies a strictly increasing natural AP. -/
theorem exists_mono_of_rectangle {P M k L H : ℕ} [NeZero P] (hk : 0 < k)
    (budget : 2 * L + 2 * k * H ≤ M) (χ : ℕ → Fin 2) (f : ZMod P → ℝ)
    (color : ∀ n : ℕ, 1 ≤ n → n ≤ M → f (n : ZMod P) = if χ n = 0 then 1 else 0)
    (count : 0 < ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r * monoScore k f x r) :
    ∃ b d : ℕ, 0 < d ∧ ∀ j < k,
      (1 ≤ b + j * d ∧ b + j * d ≤ M) ∧ χ (b + j * d) = χ b := by
  classical
  obtain ⟨x, hx⟩ := positive_term count
  obtain ⟨r, term⟩ := positive_term hx
  have wx := triangle_nonneg L x
  have wr := triangle_nonneg H r
  obtain (⟨wpos, score⟩ | ⟨neg, _⟩) := mul_pos_iff.mp term
  · obtain (⟨xl, rh⟩ | ⟨neg, _⟩) := mul_pos_iff.mp wpos
    · obtain ⟨b, d, hd, bx, dr, fit⟩ := rectangle_support budget xl rh
      have values (j : Fin k) : f (x + (j.val : ZMod P) * r) =
          if χ (b + j.val * d) = 0 then 1 else 0 := by
        rw [← bx, ← dr]
        simpa only [Nat.cast_add, Nat.cast_mul] using color _ (fit j.val j.isLt).1 (fit j.val j.isLt).2
      have uniform : ∃ c : Fin 2, ∀ j : Fin k, χ (b + j.val * d) = c := by
        unfold monoScore at score
        by_cases first : 0 < ∏ j : Fin k, f (x + (j.val : ZMod P) * r)
        · refine ⟨0, fun j => ?_⟩
          by_contra neq
          have vanish : (∏ i : Fin k, f (x + (i.val : ZMod P) * r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by rw [values, if_neg neq])
          linarith
        · have second : 0 < ∏ j : Fin k, (1 - f (x + (j.val : ZMod P) * r)) := by linarith
          refine ⟨1, fun j => ?_⟩
          have nonzero : χ (b + j.val * d) ≠ 0 := by
            intro eq
            have vanish : (∏ i : Fin k, (1 - f (x + (i.val : ZMod P) * r))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by rw [values, if_pos eq]; norm_num)
            linarith
          have two (e : Fin 2) : e = 0 ∨ e = 1 := by fin_cases e <;> simp
          exact (two _).resolve_left nonzero
      obtain ⟨c, same⟩ := uniform
      have base : χ b = c := by simpa using same ⟨0, hk⟩
      exact ⟨b, d, hd, fun j hj => ⟨fit j hj, (same ⟨j, hj⟩).trans base.symm⟩⟩
    · exact False.elim ((not_lt_of_ge wx) neg)
  · exact False.elim ((not_lt_of_ge (mul_nonneg wx wr)) neg)

#print axioms exists_mono_of_rectangle
end
end Erdos138Rectangle
