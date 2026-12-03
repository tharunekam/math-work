import Calls

namespace MO121687.Scalar

/-- A call at an intermediate strike lies below the chord between two strikes. -/
private theorem chord {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) (y : ℝ) :
    (b-a)*call y t ≤ (b-t)*call y a + (t-a)*call y b := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (y-a) (0:ℝ)) (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (y-b) (0:ℝ)) (sub_nonneg.mpr ha)
  have h₃ := mul_nonneg (sub_nonneg.mpr hb) (le_max_right (y-a) (0:ℝ))
  have h₄ := mul_nonneg (sub_nonneg.mpr ha) (le_max_right (y-b) (0:ℝ))
  unfold call at *
  rcases le_total (y-t) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

private theorem chord_eq {a b t y : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hy : y ≤ a ∨ b ≤ y) :
    (b-a)*call y t = (b-t)*call y a + (t-a)*call y b := by
  unfold call
  rcases hy with hy | hy
  · rw [max_eq_right (by linarith : y-t ≤ 0), max_eq_right (by linarith : y-a ≤ 0),
       max_eq_right (by linarith : y-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ y-t), max_eq_left (by linarith : 0 ≤ y-a),
       max_eq_left (by linarith : 0 ≤ y-b)]
    ring

private theorem avg_chord (b r : ℕ) (y : ℕ → ℝ) {a c t : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    (c-a)*avg b r (fun k => call (y k) t) ≤
    (c-t)*avg b r (fun k => call (y k) a)+(t-a)*avg b r (fun k => call (y k) c) := by
  rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add]
  exact avg_le fun k _ => chord ha hc (y k)

private theorem right_chord (m : ℕ) {a c t : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    (c-a)*right m t ≤ (c-t)*right m a+(t-a)*right m c := by
  have h := avg_chord 1 m (fun k => 2*(k:ℝ)) ha hc
  have g := avg_chord 1 m (fun k => 2*(k:ℝ)+2*m) ha hc
  unfold right
  linarith

private theorem grid_segment (m i : ℕ) {t : ℝ}
    (ha : (i:ℝ)*((m:ℝ)+1) ≤ t) (hb : t ≤ ((i:ℝ)+1)*((m:ℝ)+1))
    (ea : right m ((i:ℝ)*((m:ℝ)+1)) ≤ left m ((i:ℝ)*((m:ℝ)+1)))
    (eb : right m (((i:ℝ)+1)*((m:ℝ)+1)) ≤ left m (((i:ℝ)+1)*((m:ℝ)+1))) :
    right m t ≤ left m t := by
  let n : ℝ := (m:ℝ)+1
  let a : ℝ := (i:ℝ)*n
  let b : ℝ := ((i:ℝ)+1)*n
  change a ≤ t at ha
  change t ≤ b at hb
  change right m a ≤ left m a at ea
  change right m b ≤ left m b at eb
  have hi : ∀ k : ℕ, n*k ≤ a ∨ b ≤ n*k := by
    intro k
    rcases le_or_gt k i with h | h
    · left
      have h' : (k:ℝ) ≤ i := by exact_mod_cast h
      dsimp [a]
      rw [mul_comm (i:ℝ)]
      exact mul_le_mul_of_nonneg_left h' (by dsimp [n]; positivity)
    · right
      have h' : (i:ℝ)+1 ≤ k := by exact_mod_cast h
      dsimp [b]
      rw [mul_comm ((i:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left h' (by dsimp [n]; positivity)
  have hl : (b-a)*left m t = (b-t)*left m a+(t-a)*left m b := by
    unfold left
    rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add]
    apply avg_congr
    exact fun k _ => chord_eq ha hb (hi k)
  have hr := right_chord m ha hb
  have h₁ := mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left eb (sub_nonneg.mpr ha)
  have hpos : 0 < b-a := by
    dsimp [a,b,n]
    have : (0:ℝ) ≤ m := by positivity
    nlinarith
  apply (mul_le_mul_iff_right₀ hpos).1
  linarith

private theorem nonpos_strike (m : ℕ) {t : ℝ} (ht : t ≤ 0) : right m t = left m t := by
  have h₁ : ∀ k : ℕ, call (2*(k:ℝ)) t = 2*(k:ℝ)+(-t) := by
    intro k
    have hk : (0:ℝ) ≤ k := by positivity
    exact max_eq_left (by linarith)
  have h₂ : ∀ k : ℕ, call (2*(k:ℝ)+2*m) t = 2*(k:ℝ)+(2*m-t) := by
    intro k
    unfold call
    have hk : (0:ℝ) ≤ k := by positivity
    have hm : (0:ℝ) ≤ m := by positivity
    rw [max_eq_left (by linarith)]
    ring
  have h₃ : ∀ k : ℕ, call (((m:ℝ)+1)*k) t = ((m:ℝ)+1)*k+(-t) := by
    intro k
    apply max_eq_left
    have : 0 ≤ ((m:ℝ)+1)*k := by positivity
    linarith
  unfold right left
  simp_rw [h₁,h₂,h₃]
  rw [avg_affine, avg_affine, left_affine, Nat.cast_one]
  ring

private theorem high_strike (m : ℕ) {t : ℝ} (ht : 4*((m:ℝ)+1) ≤ t) : right m t ≤ left m t := by
  have hz (s : ℕ → ℝ) (h : ∀ k, k ≤ m → s k ≤ t) :
      avg 1 m (fun k => call (s k) t) = 0 := by
    calc
      _ = avg 1 m (fun _ => 0) :=
        avg_congr fun k hk => max_eq_right (sub_nonpos.mpr (h k hk))
      _ = 0 := avg_const .. 
  have h₁ := hz (fun k => 2*(k:ℝ)) (by
    intro k hk; have : (k:ℝ) ≤ m := by exact_mod_cast hk
    have : (0:ℝ) ≤ m := by positivity
    linarith)
  have h₂ := hz (fun k => 2*(k:ℝ)+2*m) (by
    intro k hk; have : (k:ℝ) ≤ m := by exact_mod_cast hk
    linarith)
  rw [right,h₁,h₂,zero_add,zero_div,left,← avg_const m (2*m) 0]
  exact avg_le fun _ _ => le_max_right _ _

/-- With n=m+1, this is the explicit finite-binomial-sum call inequality at
every real strike, for every n at least four. -/
theorem scalar_stop_loss {m : ℕ} (hm : 3 ≤ m) (t : ℝ) : right m t ≤ left m t := by
  let n : ℝ := (m:ℝ)+1
  obtain ⟨h₁,h₂,h₃⟩ := all_three_endpoints hm
  have h₀ := (nonpos_strike m (t := 0) le_rfl).le
  have h₄ := high_strike m (t := 4*n) le_rfl
  rcases le_total t 0 with h | h
  · exact (nonpos_strike m h).le
  rcases le_total t n with h' | h'
  · apply grid_segment m 0
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (2*n) with h'' | h''
  · apply grid_segment m 1
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (3*n) with h''' | h'''
  · apply grid_segment m 2
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (4*n) with h'''' | h''''
  · apply grid_segment m 3
    all_goals (norm_num [n] at *; assumption)
  · exact high_strike m h''''

#print axioms scalar_stop_loss
end MO121687.Scalar
