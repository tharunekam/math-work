import FleetHelpers.Nonmonochromatic
import FleetHelpers.Alteration

/-! Bounds on the scale of the density deficit as the forbidden clique order grows.
For fixed r the constants are independent of k. -/

namespace FleetHelpers.DeficitScale

open FleetHelpers.Erdos712

private theorem pow_pred {r : ℕ} (hr : 0 < r) (x : ℝ) :
    x^r = x^(r-1)*x := by
  conv_lhs => rw [show r = (r-1)+1 by omega]
  rw [pow_succ]

theorem scaled_lower {r k : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k) (hd : HasDensity k r d) :
    (r.factorial : ℝ) ≤ (2 : ℝ)^r * (k : ℝ)^(r-1) * (1-d) := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have den : 0 < ((2*k).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have alt := FleetHelpers.Alteration.density_upper_double (by omega : 0 < r) hrk hd
  have hgap : ((k+1 : ℕ) : ℝ) / (2*k).choose r ≤ 1-d := by linarith
  have nonneg : 0 ≤ 1-d := (div_nonneg (Nat.cast_nonneg _) den.le).trans hgap
  have large : (k : ℝ) ≤ (1-d)*((2*k).choose r : ℝ) := by
    have := (div_le_iff₀ den).mp hgap
    push_cast at this
    linarith
  have factorial : r.factorial * (2*k).choose r ≤ (2*k)^r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have factorialReal : (r.factorial : ℝ)*((2*k).choose r : ℝ) ≤ (2*(k : ℝ))^r := by
    exact_mod_cast factorial
  have scaled : (r.factorial : ℝ)*(k : ℝ) ≤ ((2 : ℝ)^r*(k : ℝ)^(r-1)*(1-d))*(k : ℝ) := calc
    _ ≤ (r.factorial : ℝ)*((1-d)*((2*k).choose r : ℝ)) :=
      mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)
    _ = (1-d)*((r.factorial : ℝ)*((2*k).choose r : ℝ)) := by ring
    _ ≤ (1-d)*(2*(k : ℝ))^r := mul_le_mul_of_nonneg_left factorialReal nonneg
    _ = _ := by rw [mul_pow, pow_pred (by omega : 0 < r) (k : ℝ)]; ring
  exact le_of_not_gt (fun bad => (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right bad kp))

theorem scaled_upper {r k : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k) (hd : HasDensity k r d) :
    (k : ℝ)^(r-1) * (1-d) ≤ (2*(r : ℝ))^(r-1) := by
  let q := (k-1)/(r-1)
  have rp : 0 < r-1 := by omega
  have qp : 0 < q := Nat.div_pos (by omega) rp
  have arithmetic : q*(r-1) ≤ k-1 := Nat.div_mul_le_self _ _
  have cut : q*(r-1) < k := by omega
  have next : k-1 < (q+1)*(r-1) :=
    (Nat.div_lt_iff_lt_mul rp).mp (show (k-1)/(r-1) < q+1 from Nat.lt_succ_self q)
  have factor : q+1 ≤ 2*q := by omega
  have bound : k ≤ 2*r*q := calc
    _ ≤ (q+1)*(r-1) := by omega
    _ ≤ (2*q)*r := Nat.mul_le_mul factor (by omega)
    _ = _ := by ac_rfl
  have qReal : 0 < (q : ℝ) := Nat.cast_pos.mpr qp
  have base : (k : ℝ) ≤ (2*(r : ℝ))*(q : ℝ) := by exact_mod_cast bound
  have powers := pow_le_pow_left₀ (Nat.cast_nonneg k) base (r-1)
  have lower := FleetHelpers.Nonmonochromatic.limit_lower qp hr cut hd
  have gap : 1-d ≤ (q : ℝ)/(q : ℝ)^r := by linarith
  calc
    _ ≤ (k : ℝ)^(r-1) * ((q : ℝ)/(q : ℝ)^r) :=
      mul_le_mul_of_nonneg_left gap (pow_nonneg (Nat.cast_nonneg k) _)
    _ = (k : ℝ)^(r-1)/(q : ℝ)^(r-1) := by
      rw [pow_pred (by omega : 0 < r) (q : ℝ)]
      field_simp
    _ ≤ _ := (div_le_iff₀ (pow_pos qReal _)).mpr (by simpa only [mul_pow] using powers)

/-- The two inequalities give matching powers of k across all admissible parameter pairs. -/
theorem density_deficit_bounds {r k : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hd : HasDensity k r d) :
    (r.factorial : ℝ)/(2 : ℝ)^r ≤ (k : ℝ)^(r-1)*(1-d) ∧
    (k : ℝ)^(r-1)*(1-d) ≤ (2*(r : ℝ))^(r-1) :=
  ⟨(div_le_iff₀ (by positivity)).mpr (by
      calc
        (r.factorial : ℝ) ≤ _ := scaled_lower hr hrk hd
        _ = _ := by ring), scaled_upper hr hrk hd⟩

end FleetHelpers.DeficitScale
