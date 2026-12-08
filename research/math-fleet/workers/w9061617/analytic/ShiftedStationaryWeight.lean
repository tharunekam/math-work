import LogDerivativeChain
import ShiftedDualDerivatives

namespace Fleet687.ClassicalPairs

/-- The Jacobian of the shifted-log stationary equation is the inverse
curvature of the primal phase at its critical point. -/
theorem shifted_stationary_curvature {h v : ℝ} (hp : 0 < h) (vp : 0 < v) :
    -shiftedJet h 2 (stationaryX h v) =
      v^2*Real.sqrt (h^2+4/v) := by
  let z := stationaryX h v
  have zp : 0 < z := stationaryX_pos hp.le vp
  have zhp : 0 < z+h := by linarith
  have prod : z*(z+h)=1/v := stationaryX_product vp
  have slope : 2*z+h=Real.sqrt (h^2+4/v) := by dsimp [z,stationaryX]; ring
  change -shiftedJet h 2 z = _
  calc
    _ = (2*z+h)/(z*(z+h))^2 := by
      norm_num [shiftedJet,logJet,Nat.factorial]
      field_simp [hp.ne',zp.ne',zhp.ne'] <;> ring
    _ = _ := by rw [prod,slope]; field_simp [vp.ne'] <;> ring

theorem shifted_stationary_weight {h v : ℝ} (hp : 0 < h) (vp : 0 < v) :
    (Real.sqrt (-shiftedJet h 2 (stationaryX h v)))⁻¹ =
      Real.sqrt (1/(v^2*Real.sqrt (h^2+4/v))) := by
  rw [shifted_stationary_curvature hp vp,one_div,Real.sqrt_inv]

theorem shifted_stationary_first {h v : ℝ} (hp : 0 < h) (vp : 0 < v) :
    shiftedJet h 1 (stationaryX h v) = v := by
  let z := stationaryX h v
  have zp : 0 < z := stationaryX_pos hp.le vp
  have zh : 0 < z+h := by linarith
  have pair : z*(z+h)=1/v := stationaryX_product vp
  change shiftedJet h 1 z = _
  calc
    _ = 1/(z*(z+h)) := by
      norm_num [shiftedJet,logJet,Nat.factorial]
      field_simp [zp.ne',zh.ne',hp.ne'] <;> ring
    _ = _ := by rw [pair]; field_simp [vp.ne']

#print axioms shifted_stationary_curvature
#print axioms shifted_stationary_first
end Fleet687.ClassicalPairs
