import W160Mask

namespace MathFleetFractionalRounding
open scoped BigOperators

/- The following identity is from W17 FractionalRounding, blob
ba940a1b1fcf43da8d2128813194490cc683868d. -/
noncomputable def P {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w f : V → ℝ) : ℝ :=
  Q G f + Q G (fun x => w x - f x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pair_line_identity {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w u v : V → ℝ) (t : ℝ) :
    P G w (fun x => u x + t * v x) =
      (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
  have hterm : ∀ x y : V,
      (if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
      (if G.Adj x y then (w x - (u x + t * v x)) *
        (w y - (u y + t * v y)) else 0) =
      (1 - t) * ((if G.Adj x y then u x * u y else 0) +
        (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
      t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
        (if G.Adj x y then (w x - (u x + v x)) *
          (w y - (u y + v y)) else 0)) +
      2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0) := by
    intro x y
    split_ifs <;> ring
  calc
    P G w (fun x => u x + t * v x) =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
          (if G.Adj x y then (w x - (u x + t * v x)) *
            (w y - (u y + t * v y)) else 0)) := by
      simp only [P, Q, Finset.sum_add_distrib]
    _ = ∑ x : V, ∑ y : V,
        ((1 - t) * ((if G.Adj x y then u x * u y else 0) +
          (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
        t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
          (if G.Adj x y then (w x - (u x + v x)) *
            (w y - (u y + v y)) else 0)) +
        2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm x y
    _ = (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
      simp only [P, Q, mul_add, Finset.mul_sum, Finset.sum_add_distrib]


/-- Interpolate along a nonnegative direction whose full mass is m and whose
required additional mass is r. This budget retains the quadratic drop in the
complementary energy, including when both fractional endpoint costs are different. -/
theorem nested_exact_half {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u v : V → ℝ) (r m K : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ w i)
    (hr : 0 ≤ r) (hm : 0 < m) (hrm : r ≤ m)
    (hsumu : (∑ i, u i) + r = 1 / 2) (hsumv : (∑ i, v i) = m)
    (hbudget : m * (m-r) * P G w u + m * r * P G w (fun i => u i + v i) -
      2*r*(m-r)*Q G v ≤ m^2*K) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧ P G w s ≤ K := by
  let t := r / m
  have ht0 : 0 ≤ t := div_nonneg hr hm.le
  have ht1 : t ≤ 1 := (div_le_one hm).mpr hrm
  have htm : t * m = r := div_mul_cancel₀ _ hm.ne'
  refine ⟨fun i => u i + t * v i, ?_, ?_, ?_⟩
  · intro i
    have hb := mul_le_of_le_one_left (hv i) ht1
    exact ⟨add_nonneg (hu i) (mul_nonneg ht0 (hv i)), by linarith only [hb, hcap i]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, htm]
    exact hsumu
  · rw [pair_line_identity]
    have heq : m^2 * ((1-t)*P G w u + t*P G w (fun i => u i + v i) +
          2*(t^2-t)*Q G v) = m*(m-r)*P G w u +
          m*r*P G w (fun i => u i + v i) - 2*r*(m-r)*Q G v := by
      dsimp only [t]
      field_simp [hm.ne'] <;> ring
    by_contra! h
    have hp := mul_pos (sq_pos_of_pos hm) (sub_pos.mpr h)
    nlinarith only [hp, heq, hbudget]

end MathFleetFractionalRounding
