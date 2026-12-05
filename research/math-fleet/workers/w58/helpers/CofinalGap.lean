import Mathlib

/-!
# Cofinal short gaps for convergent density sequences

Convergence, without a specified rate or even monotonicity, suffices to
find arbitrarily large indices whose fixed-step gap times the index is
arbitrarily small from above. Applied to the antitone cube extremal
densities, the gap is nonnegative.
-/

open Filter

namespace MathFleet.W58.CofinalGap

theorem cofinal_short_gap (a : ℕ → ℝ) (L : ℝ)
    (ha : Tendsto a atTop (nhds L)) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ (n : ℝ) * (a (n-k) - a n) < ε := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hδ : 0 < ε / (8 * (k : ℝ)) := by positivity
  have hev := (Metric.tendsto_nhds.mp ha) (ε / (8 * (k : ℝ))) hδ
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  let m := max (max B N) 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmB : B ≤ m := by dsimp [m]; omega
  have hmN : N ≤ m := by dsimp [m]; omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let b (t : ℕ) := a ((m+t)*k)
  by_contra! h
  have hs (t : ℕ) (ht : t < m) :
      ε ≤ (2*(m : ℝ)*(k : ℝ)) * (b t - b (t+1)) := by
    let n := (m+t+1)*k
    have hnN : N ≤ n := by
      have hmul : (m+t+1)*1 ≤ (m+t+1)*k :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Nat.mul_one] at hmul
      dsimp [n]
      omega
    have hnk : k ≤ n := by
      have hmul : 1*k ≤ (m+t+1)*k :=
        Nat.mul_le_mul_right _ (by omega)
      simpa [n] using hmul
    have hnsub : n-k = (m+t)*k := by
      dsimp [n]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    have hx : ε ≤ (n : ℝ) * (b t - b (t+1)) := by
      have hx' := h n hnN hnk
      rw [hnsub] at hx'
      simpa [b, n, Nat.add_assoc] using hx'
    have hnon : 0 ≤ b t - b (t+1) := by
      by_contra! hneg
      have hnonpos : (n : ℝ) * (b t - b (t+1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      linarith
    have hnleNat : n ≤ (2*m)*k := by
      dsimp [n]
      exact Nat.mul_le_mul_right _ (by omega)
    have hnle : (n : ℝ) ≤ 2*(m : ℝ)*(k : ℝ) := by
      exact_mod_cast hnleNat
    exact hx.trans (mul_le_mul_of_nonneg_right hnle hnon)
  have htel : ∀ t : ℕ, t ≤ m →
      (t : ℝ)*ε ≤ (2*(m : ℝ)*(k : ℝ)) * (b 0 - b t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hs t (by omega)
      push_cast
      nlinarith only [h1,h2]
  have hlarge (t : ℕ) : B ≤ (m+t)*k := by
    have hmul : (m+t)*1 ≤ (m+t)*k :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_one] at hmul
    omega
  have hb (t : ℕ) : |b t - L| < ε/(8*(k : ℝ)) := by
    simpa [b, Real.dist_eq] using hB ((m+t)*k) (hlarge t)
  have hbd : b 0 - b m < ε/(4*(k : ℝ)) := by
    have h0 := (abs_lt.mp (hb 0)).2
    have h1 := (abs_lt.mp (hb m)).1
    have heq : ε/(4*(k : ℝ)) = 2*(ε/(8*(k : ℝ))) := by ring
    linarith
  have hcap := mul_lt_mul_of_pos_left hbd
    (show 0 < 2*(m : ℝ)*(k : ℝ) by positivity)
  have heq : (2*(m : ℝ)*(k : ℝ))*(ε/(4*(k : ℝ))) = (m : ℝ)*ε/2 := by
    field_simp
    <;> ring
  rw [heq] at hcap
  have hpos : 0 < (m : ℝ)*ε := by positivity
  linarith [htel m le_rfl]

end MathFleet.W58.CofinalGap

#print axioms MathFleet.W58.CofinalGap.cofinal_short_gap
