import CriticalLine
import CanonicalLargeLog

/-!
The zero-free component calls the older one-fifth dyadic estimate twice.
At large dyadic scales the original large-scale theorem already suffices.
At arbitrary scales the stronger dyadic theorem gives this estimate after
a fixed height, which the zero-free component's existing quantifier permits.
-/

namespace Fleet687.ClassicalPairs
open Finset

def WeakDyadicAt (t : ℝ) : Prop :=
  ∀ {P m : ℕ}, 1 ≤ P → P ≤ m → m<2*P → (P:ℝ) ≤ 2*t^2 →
    ‖∑ n ∈ Icc P m, É.æ (É.Ý (t/(2*Real.pi)) n)‖^2 ≤
      2000*(P:ℝ)*(t^((1:ℝ)/5))^2

private theorem height_scale {t p : ℝ} (ht : 1024 ≤ t) (hp : p ≤ 2*t^2) :
    1 ≤ t/(2*Real.pi) ∧ t/(2*Real.pi) ≤ t ∧ p ≤ 256*(t/(2*Real.pi))^2 := by
  let c := t/(2*Real.pi)
  have tp : 0<t := by linarith
  have cp : 0<c := div_pos tp (by positivity)
  have mult : c*(2*Real.pi)=t := div_mul_cancel₀ t (by positivity)
  have factor : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have low : t ≤ 8*c := by nlinarith [mul_le_mul_of_nonneg_left factor cp.le]
  have small := pow_le_pow_left₀ tp.le low 2
  refine ⟨?_, div_le_self tp.le (by linarith [Real.pi_gt_three]), ?_⟩
  · change 1 ≤ c
    linarith
  · change p ≤ 256*c^2
    nlinarith [sq_nonneg c]

theorem weak_dyadic_large {t : ℝ} (ht : 1024 ≤ t) {P m : ℕ} (hp : 1 ≤ P)
    (left : P ≤ m) (right : m<2*P) (large : t ≤ P) (range : (P:ℝ) ≤ 2*t^2) :
    ‖∑ n ∈ Icc P m, É.æ (É.Ý (t/(2*Real.pi)) n)‖^2 ≤
      2000*(P:ℝ)*(t^((1:ℝ)/5))^2 := by
  obtain ⟨c1,ct,pr⟩ := height_scale ht range
  have sum := large_log_in_original_phase (by linarith : 0<t/(2*Real.pi)) hp left right (ct.trans large) pr
  have s := pow_le_pow_left₀ (norm_nonneg _) sum 2
  have exactSquare : (64*Real.sqrt (P:ℝ))^2=4096*(P:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg P)]
    norm_num
  rw [exactSquare] at s
  have small : (2:ℝ) ≤ t^((1:ℝ)/5) := by
    have base : (32:ℝ)^((1:ℝ)/5)=2 := by
      rw [show (32:ℝ)=2^(5:ℝ) by norm_num, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [←base]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have square := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) small 2
  have scaled := mul_le_mul_of_nonneg_left square (show 0 ≤ 2000*(P:ℝ) by positivity)
  nlinarith [Nat.cast_nonneg P]

theorem weak_dyadic_eventually {K : ℝ} (hK : 1 ≤ K) (strong : É.W843DyadicBound K) :
    ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → WeakDyadicAt t := by
  refine ⟨max 1024 (K^30),?_⟩
  intro t tall P m hp left right pr
  have ht : 1024 ≤ t := (le_max_left _ _).trans tall
  have tp : 0<t := by linarith
  have k0 : 0 ≤ K := by linarith
  have base : (K^30)^((1:ℝ)/30)=K := by
    calc
      _ = (K^(30:ℝ))^((1:ℝ)/30) := by norm_num
      _ = _ := by rw [←Real.rpow_mul k0]; norm_num
  have k : K ≤ t^((1:ℝ)/30) := by
    rw [←base]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans tall) (by norm_num)
  obtain ⟨c1,ct,pr'⟩ := height_scale ht pr
  have trace := strong _ P m c1 hp left right pr'
  have cp : 0 ≤ t/(2*Real.pi) := by linarith
  have pref : K*(t/(2*Real.pi))^((1351:ℝ)/8200) ≤ t^((1:ℝ)/5) := by
    calc
      _ ≤ t^((1:ℝ)/30)*t^((1351:ℝ)/8200) :=
        mul_le_mul k (Real.rpow_le_rpow cp ct (by norm_num)) (by positivity) (by positivity)
      _ = t^((1:ℝ)/30+1351/8200) := (Real.rpow_add tp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have bound : ‖∑ n ∈ Icc P m, É.æ (É.Ý (t/(2*Real.pi)) n)‖ ≤
      Real.sqrt (P:ℝ)*t^((1:ℝ)/5) := by
    apply trace.trans
    calc
      _ = Real.sqrt (P:ℝ)*(K*(t/(2*Real.pi))^((1351:ℝ)/8200)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pref (Real.sqrt_nonneg _)
  have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg P)] at sq
  nlinarith [mul_nonneg (Nat.cast_nonneg P) (sq_nonneg (t^((1:ℝ)/5)))]

#print axioms weak_dyadic_large
#print axioms weak_dyadic_eventually
end Fleet687.ClassicalPairs
