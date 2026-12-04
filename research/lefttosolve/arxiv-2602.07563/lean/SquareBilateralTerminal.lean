import SquareBilateralBounds

noncomputable section

namespace WastlundSquareBilateral

open WastlundSquareQueue

private theorem scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    q b d = (a/b)^d * q a d := by
  cases d with
  | zero => simp [q]
  | succ d =>
    simp only [q, pow_succ, div_pow, mul_pow]
    field_simp [ha.ne', hb.ne'] <;> ring

private theorem back (a : ℝ) (ha : 0 < a) (d : ℕ) :
    q a d = (if d+1=1 then (13/10:ℝ)*a else (87/20:ℝ)*a)*q a (d+1) := by
  cases d with
  | zero => norm_num [q]; field_simp [ha.ne'] <;> ring
  | succ d =>
    have h : d+1+1 ≠ 1 := by omega
    simp only [if_neg h, q, pow_succ]
    field_simp [ha.ne'] <;> ring

theorem dominates (l d : ℕ) (hl : 1 ≤ l) :
    q ((l:ℝ)+1) (d+1) + q l d ≤ ((14/5:ℝ)*(d+1)*l-1) * q l (d+1) := by
  have hr : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hq := (positive hr (d+1)).le
  rw [scale (l:ℝ) (l+1) hr (by linarith) (d+1), back (l:ℝ) hr d, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hq
  simpa only [Nat.cast_add, Nat.cast_one] using ratios l (d+1) hl (by omega)

theorem triangle (k : ℕ) (hk : 2 ≤ k) (w : ℂ)
    (hw : (14/5:ℝ)*k*((k:ℝ)-1) ≤ ‖w‖)
    (P : ℕ → ℕ → ℂ) (first : ∀ i, P i 0 = 1)
    (outside : ∀ i d, i < d → P i d = 0)
    (row : ∀ i d : ℕ, i+1 ≤ k-1 → d+1 ≤ i+1 →
      squareHold k (i+1:ℕ) (d+1:ℕ) w * P (i+1) (d+1) =
        P i (d+1) + squareInjection k (i+1:ℕ) (d+1:ℕ) * P (i+1) d) :
    ∀ i, i ≤ k-1 → ∀ d, ‖P i d‖ ≤ q ((k-i:ℕ):ℝ) d := by
  intro i
  induction i with
  | zero =>
    intro hi d
    cases d with
    | zero => simp [first, q]
    | succ d =>
      rw [outside 0 _ (by omega), norm_zero]
      apply (positive _ _).le
      exact_mod_cast (show 0<k-0 by omega)
  | succ i ih =>
    intro hik d
    induction d with
    | zero => simp [first, q]
    | succ d ihd =>
      have hl : 1 ≤ k-(i+1) := by omega
      have hrl : 0 < ((k-(i+1):ℕ):ℝ) := by exact_mod_cast (show 0<k-(i+1) by omega)
      by_cases hdi : d+1 ≤ i+1
      · have hd : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast (show 1≤d+1 by omega)
        have hd' : ((d+1:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast hdi
        have hi' : ((i+1:ℕ):ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show i+1+1≤k by omega)
        have hh := pivot w hd hd' hi' hw
        have hnki : i+1 ≤ k := by omega
        have hscale : ((k-(i+1):ℕ):ℝ) = (k:ℝ) - ((i+1:ℕ):ℝ) := Nat.cast_sub hnki
        rw [← hscale] at hh
        have hpos : 0 < (14/5:ℝ)*((d+1:ℕ):ℝ)*((k-(i+1):ℕ):ℝ)-1 := by
          have hrl' : (1:ℝ) ≤ ((k-(i+1):ℕ):ℝ) := by exact_mod_cast hl
          nlinarith [mul_le_mul hd hrl' (by norm_num : (0:ℝ) ≤ 1) (by linarith)]
        have hi0 : 0 ≤ (((i+1:ℕ):ℝ)-((d+1:ℕ):ℝ)+1)/(k:ℝ) :=
          div_nonneg (by linarith) (Nat.cast_nonneg _)
        have hkk : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
        have hy : ‖squareInjection k (i+1:ℕ) (d+1:ℕ)‖ ≤ 1 := by
          unfold squareInjection
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi0,div_le_one hkk]
          linarith
        have hold := ih (by omega) (d+1)
        have hidx : ((k-i:ℕ):ℝ) = ((k-(i+1):ℕ):ℝ)+1 := by
          exact_mod_cast (show k-i=k-(i+1)+1 by omega)
        rw [hidx] at hold
        have step := dominates (k-(i+1)) d hl
        have calcNorm : ‖squareHold k (i+1:ℕ) (d+1:ℕ) w‖ * ‖P (i+1) (d+1)‖ ≤
            q (((k-(i+1):ℕ):ℝ)+1) (d+1) + q ((k-(i+1):ℕ):ℝ) d := by
          rw [← norm_mul, row i d hik hdi]
          apply (norm_add_le _ _).trans
          rw [norm_mul]
          have hmul := mul_le_mul hy ihd (norm_nonneg (P (i+1) d)) (show (0:ℝ)≤1 by norm_num)
          exact add_le_add hold (by simpa only [one_mul] using hmul)
        apply (mul_le_mul_iff_right₀ hpos).mp
        apply (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (calcNorm.trans _)
        simpa only [Nat.cast_add, Nat.cast_one] using step
      · rw [outside (i+1) (d+1) (by omega),norm_zero]
        exact (positive hrl _).le

/-- Uniform nonvanishing across the physical pole in the whole punctured
5/(14k(k−1)) neighborhood, with an explicit dimension-independent margin. -/
theorem terminal (k : ℕ) (hk : 2 ≤ k) (w : ℂ)
    (hw : (14/5:ℝ)*k*((k:ℝ)-1) ≤ ‖w‖)
    (P : ℕ → ℕ → ℂ) (first : ∀ i, P i 0 = 1)
    (outside : ∀ i d, i < d → P i d = 0)
    (row : ∀ i d : ℕ, i+1 ≤ k-1 → d+1 ≤ i+1 →
      squareHold k (i+1:ℕ) (d+1:ℕ) w * P (i+1) (d+1) =
        P i (d+1) + squareInjection k (i+1:ℕ) (d+1:ℕ) * P (i+1) d) :
    (1/871:ℝ) ≤ ‖(1:ℂ)+tailSum (P (k-1)) (k-1)‖ := by
  have hi := triangle k hk w hw P first outside row (k-1) le_rfl
  have hl : k-(k-1)=1 := by omega
  rw [hl,Nat.cast_one] at hi
  have hb := tail (P (k-1)) (fun d => hi (d+1)) (k-1)
  have hn := norm_sub_le ((1:ℂ)+tailSum (P (k-1)) (k-1)) (tailSum (P (k-1)) (k-1))
  rw [add_sub_cancel_right, norm_one] at hn
  have hp : 0 ≤ (20/87:ℝ)^(k-1) := by positivity
  linarith

end WastlundSquareBilateral
