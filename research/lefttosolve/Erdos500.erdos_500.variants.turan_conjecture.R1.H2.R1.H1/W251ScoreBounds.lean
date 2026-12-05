import W251ScoreExpectation

/-! # Uniform range of the integer six-slot score

The bound allows every labeled triple system, including samples with repeated
vertices. Its constants are attained on unrestricted labeled six-vertex systems.
-/

namespace W251ScoreBounds

open W251Flags W251ScoreExpectation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem type1_bounds :
    ∀ x y : Fin 64, -96 ≤ correction 1 x y ∧ correction 1 x y ≤ 192 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem type3_bounds :
    ∀ x y : Fin 64, -249 ≤ correction 3 x y ∧ correction 3 x y ≤ 537 := by decide

private theorem correction_vanishes {r x y : ℕ} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    correction r x y = 0 := by
  unfold correction
  split <;> simp_all

private theorem extension_lt (e : ℕ → ℕ → ℕ → ℕ) (he : ∀ a b c, e a b c ≤ 1) (v : ℕ) :
    extension e v < 64 := by
  unfold extension
  have := he 0 1 v
  have := he 0 2 v
  have := he 0 3 v
  have := he 1 2 v
  have := he 1 3 v
  have := he 2 3 v
  omega

theorem score_bounds (e : ℕ → ℕ → ℕ → ℕ) (he : ∀ a b c, e a b c ≤ 1) :
    -537 ≤ scoreOf e ∧ scoreOf e ≤ 289 := by
  let x : Fin 64 := ⟨extension e 4, extension_lt e he 4⟩
  let y : Fin 64 := ⟨extension e 5, extension_lt e he 5⟩
  have ha := he 0 1 2
  have hb := he 0 3 4
  have hbit : (e 0 3 4 : ℤ) = 0 ∨ (e 0 3 4 : ℤ) = 1 := by omega
  by_cases h1 : rootType e = 1
  · have ha' : (e 0 1 2 : ℤ) = 1 := by unfold rootType at h1; omega
    have hc := type1_bounds x y
    unfold scoreOf
    rw [h1, ha']
    rcases hbit with h | h <;> rw [h] <;> dsimp [x, y] at hc ⊢ <;> omega
  by_cases h3 : rootType e = 3
  · have ha' : (e 0 1 2 : ℤ) = 1 := by unfold rootType at h3; omega
    have hc := type3_bounds x y
    unfold scoreOf
    rw [h3, ha']
    rcases hbit with h | h <;> rw [h] <;> dsimp [x, y] at hc ⊢ <;> omega
  · have ha' : (e 0 1 2 : ℤ) = 0 ∨ (e 0 1 2 : ℤ) = 1 := by omega
    unfold scoreOf
    simp only [correction_vanishes h1 h3, sub_zero]
    rcases ha' with hx | hx <;> rcases hbit with hy | hy <;> rw [hx, hy] <;> norm_num

/-- The range bound for the statistic passed directly to sampling. -/
theorem sample_score_bounds {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ)
    (he : ∀ a b c, e a b c ≤ 1) (s : Fin 6 → Fin n) :
    (-537 : ℝ) ≤ (sampleScore e s : ℝ) ∧ (sampleScore e s : ℝ) ≤ 289 := by
  have h := score_bounds (sampleEdge e s) (fun _ _ _ => he _ _ _)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end W251ScoreBounds
