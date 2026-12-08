import LogDerivativeChain
import LogWindowPhase

namespace Fleet687.ClassicalPairs
open Set Filter Topology

noncomputable def angularLogJet (T : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (2*Real.pi*T)*logJet k (max (1/2) x)

theorem angularLog_continuous (T : ℝ) : Continuous (angularLogJet T 0) := by
  have h : Continuous (fun x : ℝ ↦ Real.log (max (1/2) x)) :=
    (continuous_const.max continuous_id).log (fun x ↦
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ x)).ne')
  exact continuous_const.mul h

theorem angularLog_derivative (T : ℝ) (k : ℕ) {x : ℝ} (hx : 1/2 < x) :
    HasDerivAt (angularLogJet T k) (angularLogJet T (k+1) x) x := by
  have xp : 0 < x := by linarith
  have same : angularLogJet T k =ᶠ[nhds x] (fun z ↦ (2*Real.pi*T)*logJet k z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simp [angularLogJet,max_eq_right (le_of_lt hz)]
  rw [angularLogJet, max_eq_right hx.le]
  exact ((logJet_derivative k xp).const_mul (2*Real.pi*T)).congr_of_eventuallyEq same

theorem angularLog_fourth_bounds {T P x : ℝ} (t : 0 < T) (p : 1 ≤ P)
    (left : P ≤ x) (right : x ≤ 2*P) :
    |angularLogJet T 3 x| ≤ 16*T/P^3 ∧
      angularLogJet T 4 x ≤ -(T/(4*P^4)) := by
  have pp : 0 < P := by linarith
  have xp : 0 < x := pp.trans_le left
  have height := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos) t
  have upper : 2*Real.pi*T ≤ 8*T := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) t.le
  have lower : T ≤ 2*Real.pi*T := by nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three]) t.le]
  have same := max_eq_right (show (1:ℝ)/2 ≤ x by linarith)
  have tri : angularLogJet T 3 x = (2*Real.pi*T)*(2/x^3) := by norm_num [angularLogJet,logJet,same,Nat.factorial]
  have quart : angularLogJet T 4 x = -((2*Real.pi*T)*(6/x^4)) := by
    norm_num [angularLogJet,logJet,same,Nat.factorial] <;> ring
  constructor
  · rw [tri,abs_of_pos (by positivity)]
    calc
      _ ≤ (8*T)*(2/P^3) := mul_le_mul upper
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ pp.le left 3))
        (by positivity) (by positivity)
      _ = _ := by ring
  · rw [quart,neg_le_neg_iff]
    have powers := pow_le_pow_left₀ xp.le right 4
    have denom : 6/(2*P)^4 ≤ 6/x^4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) powers
    calc
      T/(4*P^4) ≤ T*(6/(2*P)^4) := by
        field_simp [pp.ne'] <;> nlinarith
      _ ≤ _ := mul_le_mul lower denom (by positivity) height.le

theorem angularLog_phase (T x : ℝ) : cisPhase (angularLogJet T 0 x) = windowLog T x := by
  unfold angularLogJet windowLog
  congr 1
  change (2*Real.pi*T)*Real.log (max (1/2) x) = _
  ring

#print axioms angularLog_fourth_bounds
end Fleet687.ClassicalPairs
