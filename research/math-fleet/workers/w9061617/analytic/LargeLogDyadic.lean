import TruncatedPoisson
import LargeLogModes
import IntegerWindowModes

namespace Fleet687.ClassicalPairs
open Set Finset MeasureTheory

theorem large_log_poisson {c : ℝ} {P m : ℕ} (cp : 0<c) (P1 : 1 ≤ P)
    (pm : P ≤ m) (right : m<2*P) (cP : c ≤ P) (range : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n∈Icc P m,windowLog c n‖ ≤ 64*Real.sqrt (P:ℝ) := by
  have p1 : (1:ℝ) ≤ P := by exact_mod_cast P1
  have pp : (0:ℝ)<P := by linarith
  have pr : (P:ℝ) ≤ m := by exact_mod_cast pm
  have mr : (m:ℝ) ≤ 2*P := by exact_mod_cast right.le
  have root1 : 1 ≤ Real.sqrt (P:ℝ) := by simpa using Real.sqrt_le_sqrt p1
  by_cases small : P<64
  · have card : (Icc P m).card ≤ P := by rw [Nat.card_Icc]; omega
    calc
      _ ≤ ∑ n∈Icc P m, ‖windowLog c n‖ := norm_sum_le _ _
      _ = ((Icc P m).card:ℝ) := by simp [windowLog_norm]
      _ ≤ P := by exact_mod_cast card
      _ ≤ _ := by
        have : (P:ℝ)<64 := by exact_mod_cast small
        linarith
  have root8 : 8 ≤ Real.sqrt (P:ℝ) := by
    have big : (64:ℝ) ≤ P := by exact_mod_cast (show 64 ≤ P by omega)
    convert Real.sqrt_le_sqrt big using 1 <;> norm_num
  let U := 2*Real.pi
  let p := fun x:ℝ ↦ U*(c/x)
  let dp := fun x:ℝ ↦ U*(-c/x^2)
  have up : 0<U := by dsimp [U]; positivity
  have u8 : U ≤ 8 := by dsimp [U]; linarith [Real.pi_lt_four]
  have interval : uIcc (P:ℝ) m=Icc (P:ℝ) m := uIcc_of_le pr
  have xx (x:ℝ) (hx:x∈uIcc (P:ℝ) m) : (P:ℝ) ≤ x :=
    (interval ▸ hx).1
  have xp (x:ℝ) (hx:x∈uIcc (P:ℝ) m) : 0<x := pp.trans_le (xx x hx)
  have entry := truncated_poisson_window (K:=8) pm (by decide) (windowLog c) (windowLog_continuous c)
    p dp (M:=8) (by norm_num) (fun x hx ↦ by
      change |U*(c/x)| ≤ 8
      rw [abs_of_nonneg (mul_nonneg up.le (div_nonneg cp.le (xp x hx).le))]
      have low := (div_le_one (xp x hx)).mpr (cP.trans (xx x hx))
      exact (mul_le_mul_of_nonneg_left low up.le).trans (by simpa using u8))
    (fun x hx ↦ windowLog_derivative (by linarith [xx x hx] : 1/2<x))
    (fun x hx ↦ by
      simpa only [Int.cast_zero,sub_zero] using (logWindow_second (c:=c) (xp x hx) 0).const_mul U)
    (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx ↦
      pow_ne_zero _ (xp x hx).ne'))) (fun x _ ↦ windowLog_norm c x) (Or.inr (fun x _ ↦
      mul_nonpos_of_nonneg_of_nonpos up.le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le)
        (sq_nonneg _))))
  let J := windowMode P m (windowLog c)
  have same (k:ℤ) : J k=logOscInt P m c k := mode_integral_log P1 pm c k
  obtain ⟨zero,one,other⟩ := large_log_mode_bounds p1 cp pr mr cP range
  have block := seventeen_modes J (B₀:=22*Real.sqrt (P:ℝ)) (B₁:=24*Real.sqrt (P:ℝ))
    (by simpa only [same] using zero) (by simpa only [same] using one)
    (fun k hk ↦ by simpa only [same] using other k hk)
  let T := (∑ n∈Ico P m,windowLog c n)/2 + (∑ n∈Ico P m,windowLog c ((n:ℝ)+1))/2
  let B := J 0+∑ n∈Finset.range 8, (J ((n:ℤ)+1)+J (-((n:ℤ)+1)))
  change ‖T-B‖ ≤ 16 at entry
  change ‖B‖ ≤ _ at block
  have center : ‖T‖ ≤ 16+(22*Real.sqrt (P:ℝ)+24*Real.sqrt (P:ℝ)+60) := by
    simpa only [sub_add_cancel] using (norm_add_le (T-B) B).trans (add_le_add entry block)
  have ends : ‖(windowLog c P+windowLog c m)/2‖ ≤ 1 := by
    rw [norm_div]
    have bound := norm_add_le (windowLog c P) (windowLog c m)
    rw [windowLog_norm,windowLog_norm] at bound
    norm_num
    linarith
  have trap : (∑ n∈Icc P m,windowLog c n)=T+(windowLog c P+windowLog c m)/2 := by
    simpa only [T,Nat.cast_add,Nat.cast_one] using integer_trapezoid (fun n:ℕ ↦ windowLog c n) pm
  rw [trap]
  exact (norm_add_le _ _).trans (by linarith)

#print axioms large_log_poisson
end Fleet687.ClassicalPairs
