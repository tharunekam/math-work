import LogWindowPhase
import SecondDerivativeIntegral

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

noncomputable def logOscInt (P b c : ℝ) (k : ℤ) : ℂ :=
  ∫ x in P..b, cisPhase ((2*Real.pi)*logWindowPhase c k x)

theorem large_log_mode_bounds {P b c : ℝ} (P1 : 1 ≤ P) (cp : 0<c)
    (ab : P ≤ b) (top : b ≤ 2*P) (cP : c ≤ P) (range : P ≤ 256*c^2) :
    ‖logOscInt P b c 0‖ ≤ 22*Real.sqrt P ∧ ‖logOscInt P b c 1‖ ≤ 24*Real.sqrt P ∧
      ∀ k:ℤ, k ≤ -1 ∨ 2 ≤ k → ‖logOscInt P b c k‖ ≤ 4 := by
  let U := 2*Real.pi
  have u6 : 6<U := by dsimp [U]; linarith [Real.pi_gt_three]
  have up : 0<U := by linarith
  have pp : 0<P := by linarith
  have xp (x:ℝ) (hx:x ∈ Icc P b) : 0<x := pp.trans_le hx.1
  have cs : ContinuousOn (fun x:ℝ ↦ -c/x^2) (Icc P b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx ↦ pow_ne_zero _ (xp x hx).ne')
  have sign (x:ℝ) (_hx:x∈Icc P b) : -c/x^2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (sq_nonneg _)
  have fst (k:ℤ) {lam:ℝ} (lp : 0<lam) (bound : ∀ x∈Icc P b, lam ≤ |c/x-k|) :
      ‖logOscInt P b c k‖ ≤ 4/(U*lam) := by
    apply first_derivative_integral (logWindowPhase c k) (fun x ↦ c/x-k) (fun x ↦ -c/x^2)
        ab up lp
    all_goals rw [uIcc_of_le ab]
    · exact fun x hx ↦ logWindow_derivative (xp x hx) k
    · exact fun x hx ↦ logWindow_second (xp x hx) k
    · exact cs
    · exact bound
    · exact Or.inr sign
  have ratio : P/c ≤ 16*Real.sqrt P := by
    have root : Real.sqrt P ≤ 16*c := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    apply (div_le_iff₀ cp).2
    calc
      P = Real.sqrt P*Real.sqrt P := (Real.mul_self_sqrt pp.le).symm
      _ ≤ Real.sqrt P*(16*c) := mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg P)
      _ = _ := by ring
  have sr : 1 ≤ Real.sqrt P := by simpa using Real.sqrt_le_sqrt P1
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 4/(U*(c/(2*P))) := fst 0 (by positivity) (fun x hx ↦ by
        have low := div_le_div_of_nonneg_left cp.le (xp x hx) (hx.2.trans top)
        simpa only [Int.cast_zero,sub_zero,abs_of_nonneg (div_nonneg cp.le (xp x hx).le)] using low)
      _ = (8/U)*(P/c) := by field_simp [up.ne',pp.ne',cp.ne'] <;> ring
      _ ≤ (4/3:ℝ)*(16*Real.sqrt P) := mul_le_mul
        ((div_le_iff₀ up).mpr (by linarith)) ratio (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · by_cases low : 2*c ≤ P
    · have est := fst 1 (show (0:ℝ)<1/2 by norm_num) (fun x hx ↦ by
        have sep : c/x ≤ 1/2 := (div_le_iff₀ (xp x hx)).mpr (by linarith [hx.1])
        rw [Int.cast_one,abs_of_nonpos (by linarith)]
        linarith)
      have two : 4/(U*(1/2)) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact est.trans (two.trans (by linarith))
    · let μ := c/(4*P^2)
      have mu : 0<μ := by dsimp [μ]; positivity
      have high := second_derivative_integral (logWindowPhase c 1) (fun x ↦ c/x-(1:ℤ))
        (fun x ↦ -c/x^2) ab up mu (fun x hx ↦ logWindow_derivative (xp x hx) 1)
        (fun x hx ↦ logWindow_second (xp x hx) 1) cs (fun x hx ↦ by
          rw [abs_div,abs_neg,abs_of_pos cp,abs_of_nonneg (sq_nonneg x)]
          apply div_le_div_of_nonneg_left cp.le (sq_pos_of_ne_zero (xp x hx).ne')
          have h := pow_le_pow_left₀ (xp x hx).le (hx.2.trans top) 2
          nlinarith) (Or.inr sign)
      refine high.trans ((div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos up mu))).mpr ?_)
      have sq : (24*Real.sqrt P*Real.sqrt (U*μ))^2=144*U*c/P := by
        dsimp [μ]
        rw [mul_pow,mul_pow,Real.sq_sqrt pp.le,Real.sq_sqrt (by positivity)]
        field_simp [pp.ne'] <;> ring
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [sq]
      apply (le_div_iff₀ pp).mpr
      nlinarith [mul_nonneg (show 0 ≤ U-6 by linarith) cp.le]
  · intro k hk
    have est := fst k zero_lt_one (fun x hx ↦ by
      have vx : 0 ≤ c/x := div_nonneg cp.le (xp x hx).le
      have wx : c/x ≤ 1 := (div_le_one (xp x hx)).2 (cP.trans hx.1)
      rcases hk with neg | pos
      · have m : (k:ℝ) ≤ -1 := by exact_mod_cast neg
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have m : (2:ℝ) ≤ k := by exact_mod_cast pos
        rw [abs_of_nonpos (by linarith)]
        linarith)
    exact est.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

#print axioms large_log_mode_bounds
end Fleet687.ClassicalPairs
