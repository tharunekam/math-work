import CriticalLine

/-!
Both one-fifth estimates in the zero-free argument can use the stronger dyadic
bound once the outer height threshold absorbs its constant.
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

def EventualWeakDyadic : Prop := ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → WeakDyadicAt t

theorem weak_dyadic_eventually {K : ℝ} (hK : 1 ≤ K) (strong : É.W843DyadicBound K) :
    EventualWeakDyadic := by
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

#print axioms weak_dyadic_eventually
end Fleet687.ClassicalPairs
