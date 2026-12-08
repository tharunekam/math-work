import ShiftedStationaryWeight
import StationaryCommonFresnel
import TiltedPhaseJets

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

/-- Interior B-transform for the actual shifted logarithm. The constants hold
for every positive shift h at most one. -/
theorem normalized_shifted_stationary {a b h v U : ℝ} (up : 0 < U) (hp : 0 < h) (h1 : h ≤ 1)
    (vp : 0 < v) (a1 : 1 ≤ a) (b2 : b ≤ 2) (z1 : 1 ≤ stationaryX h v)
    (z2 : stationaryX h v ≤ 2) (left : a ≤ stationaryX h v-4*U^(-(2:ℝ)/5))
    (right : stationaryX h v+4*U^(-(2:ℝ)/5) ≤ b) :
    ‖(∫ x in a..b, cisPhase (U*(shiftedLog h x-v*x))) -
      cisPhase (U*shiftedLegendre h v) *
        ((Real.sqrt (1/(v^2*Real.sqrt (h^2+4/v)))/Real.sqrt U) • fresnelBlock (-1) (U^((1:ℝ)/10)))‖ ≤
      600*U^(-(3:ℝ)/5) := by
  let z := stationaryX h v
  let F := tiltJet (shiftedJet h) v
  let κ := -shiftedJet h 2 z
  have chain (k : ℕ) (x : ℝ) (xp : 0 < x) : HasDerivAt (F k) (F (k+1) x) x :=
    tiltJet_derivative (shiftedJet h) v (fun n ↦ shiftedJet_derivative hp xp n) k
  have pos {x : ℝ} (hx : x ∈ Icc a b) : 0 < x := by linarith [hx.1]
  have bounds {x : ℝ} (x1 : 1 ≤ x) (x2 : x ≤ 2) :
      2/27 ≤ -F 2 x ∧ -F 2 x ≤ 2 ∧ |F 3 x| ≤ 6 := by
    have xp : 0 < x := by linarith
    simpa only [F,tiltJet,shiftedJet_iterated hp xp] using shifted_curvature_range hp h1 x1 x2
  have low : 2/27 ≤ κ := (bounds z1 z2).1
  have high : κ ≤ 2 := (bounds z1 z2).2.1
  have kp : 0 < κ := by linarith
  have sk := Real.sqrt_pos.2 kp
  have rootlow : 1/4 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith)
  have roothigh : Real.sqrt κ ≤ 2 := by
    calc
      _ ≤ Real.sqrt ((2:ℝ)^2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by norm_num
  have qpos : 0 < U^(-(2:ℝ)/5) := Real.rpow_pos_of_pos up _
  have width : U^(-(2:ℝ)/5)/Real.sqrt κ ≤ 4*U^(-(2:ℝ)/5) := by
    apply (div_le_iff₀ sk).2
    nlinarith [mul_le_mul_of_nonneg_left rootlow qpos.le]
  have critical : F 1 z = 0 := by simp [F,tiltJet,z,shifted_stationary_first hp vp]
  have curvature : iteratedDeriv 2 (F 0) z = -κ := by
    rw [jet_iterated F chain 2 (by linarith [z1] : 0 < z)]
    simp [F,κ,tiltJet]
  have trial := stationary_common_fresnel (F 0) (F 1) (F 2) up (by norm_num : (0:ℝ)<2/27)
    (by norm_num : (0:ℝ) ≤ 6) kp (by dsimp [z] at *; linarith) (by dsimp [z] at *; linarith)
    (fun x hx ↦ chain 0 x (pos hx)) (fun x hx ↦ chain 1 x (pos hx))
    (fun x hx ↦ (chain 2 x (pos hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ by linarith [(bounds (a1.trans hx.1) (hx.2.trans b2)).1]) critical curvature
    (fun x hx ↦ by
      have xp := pos hx
      change ContDiffAt ℝ 3 (fun w : ℝ ↦ (Real.log w-Real.log (w+h))/h-v*w) x
      fun_prop (disch := positivity))
    (fun x hx ↦ by
      rw [jet_iterated F chain 3 (pos hx)]
      exact (bounds (a1.trans hx.1) (hx.2.trans b2)).2.2)
  have weight : (Real.sqrt U*Real.sqrt κ)⁻¹ =
      Real.sqrt (1/(v^2*Real.sqrt (h^2+4/v)))/Real.sqrt U := by
    rw [mul_inv_rev,div_eq_mul_inv]
    exact congrArg (fun x : ℝ ↦ x*(Real.sqrt U)⁻¹) (shifted_stationary_weight hp vp)
  rw [weight] at trial
  refine trial.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have inv : 1/κ ≤ 27/2 := (div_le_iff₀ kp).2 (by linarith)
  have power := pow_le_pow_left₀ (by positivity : 0 ≤ 1/κ) inv 2
  rw [div_pow,one_pow] at power
  calc
    6/(3*κ^2)+8*Real.sqrt κ/(2/27) = 2*(1/κ^2)+108*Real.sqrt κ := by ring
    _ ≤ 600 := by linarith

#print axioms normalized_shifted_stationary
end Fleet687.ClassicalPairs
