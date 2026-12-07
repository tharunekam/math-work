import FleetHelpers.OddSimplexDensity

open Filter
open scoped Topology

namespace FleetHelpers.OddSimplexDensity

open FleetHelpers.Erdos712

/-- The error in the registered finite bound vanishes as the order grows. -/
theorem polynomial_bound {a : ℕ} {d : ℝ} (odd : Odd (a+1)) (hd : HasDensity (a+2) (a+1) d) :
    let r : ℝ := (a+1 : ℕ)
    r*(r+2)*d^2 ≤ (r+2)*(r-2)*d+r := by
  let r : ℝ := (a+1 : ℕ)
  let p := fun n => edgeDensity n (a+2) (a+1)
  let f := fun x : ℝ => r*(r+2)*x^2-(r+2)*(r-2)*x-r
  have hr : 0 < r := by dsimp [r]; positivity
  have cont : Continuous f := by dsimp [f]; fun_prop
  have lim : Tendsto (fun n => f (p n)) atTop (𝓝 (f d)) :=
    (cont.tendsto d).comp hd
  change r*(r+2)*d^2 ≤ (r+2)*(r-2)*d+r
  by_contra! bad
  have positive : 0 < f d := by dsimp [f]; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(r+2)/(f d/2))
  have threshold := (div_lt_iff₀ (by linarith : 0 < f d/2)).mp hm
  have ev := (tendsto_order.mp lim).1 (f d/2) (by linarith)
  obtain ⟨n,hn,large⟩ := (ev.and (eventually_ge_atTop (m+a+3))).exists
  have order : a+3 ≤ n := by omega
  have wide : (m : ℝ) ≤ ((n-a : ℕ) : ℝ) := by exact_mod_cast (show m≤n-a by omega)
  have bound : ((n-a : ℕ) : ℝ)*f (p n) ≤ 2*(r+2)*p n-r := finite order odd
  obtain ⟨F,hu,hf,he⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n
    (show a+1 ≤ a+2 by omega)
  have sub : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard (a+1) :=
    fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu x hx⟩
  have cap : F.card ≤ n.choose (a+1) := by simpa using Finset.card_le_card sub
  have den : (0 : ℝ) < n.choose (a+1) := by exact_mod_cast Nat.choose_pos (by omega : a+1≤n)
  have unit : p n ≤ 1 := by
    dsimp [p,edgeDensity]
    apply (div_le_iff₀ den).mpr
    rw [one_mul,← he]
    exact_mod_cast cap
  have left := mul_le_mul_of_nonneg_right wide (show 0 ≤ f d/2 by linarith)
  have middle := mul_le_mul_of_nonneg_left hn.le (show (0 : ℝ) ≤ (n-a : ℕ) by positivity)
  have right := mul_le_mul_of_nonneg_left unit (show 0 ≤ 2*(r+2) by linarith)
  linarith only [threshold,left,middle,bound,right,hr]

/-- Solve the quadratic for an explicit upper endpoint. -/
theorem upper_root {r d : ℝ} (rank : 0 < r)
    (poly : r*(r+2)*d^2 ≤ (r+2)*(r-2)*d+r) :
    d ≤ ((r-2)+Real.sqrt ((r-2)^2+4*r^2/(r+2)))/(2*r) := by
  let rad := (r-2)^2+4*r^2/(r+2)
  have rad_nonneg : 0 ≤ rad := by dsimp [rad]; positivity
  have sq := Real.sq_sqrt rad_nonneg
  have sqrt_pos := Real.sqrt_nonneg rad
  have exp : (r+2)*rad=(r+2)*(r-2)^2+4*r^2 := by
    dsimp [rad]
    field_simp [show r+2≠0 by linarith] <;> ring
  have product : (r+2)*((2*r*d-(r-2))^2-rad) =
      4*r*(r*(r+2)*d^2-(r+2)*(r-2)*d-r) := by
    linear_combination -exp
  have nonpos : (r+2)*((2*r*d-(r-2))^2-rad) ≤ 0 := by
    rw [product]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have unscale := (mul_nonpos_iff_of_pos_left (show 0<r+2 by linarith)).mp nonpos
  apply (le_div_iff₀ (show 0<2*r by positivity)).mpr
  change d*(2*r) ≤ (r-2)+Real.sqrt rad
  by_contra! gt
  have lo : 0 < 2*r*d-(r-2)-Real.sqrt rad := by nlinarith only [gt]
  have hi : 0 < 2*r*d-(r-2)+Real.sqrt rad := by linarith
  nlinarith only [mul_pos lo hi,sq,unscale]

theorem registered_upper {r : ℕ} {d : ℝ} (odd : Odd r) (rank : 2<r)
    (hd : HasDensity (r+1) r d) :
    d ≤ (((r : ℝ)-2)+Real.sqrt (((r : ℝ)-2)^2+4*(r : ℝ)^2/((r : ℝ)+2)))/(2*(r : ℝ)) := by
  cases r with
  | zero => omega
  | succ a => exact upper_root (by positivity) (polynomial_bound odd hd)

/-- For every admissible odd rank the quadratic excludes the general
simplex endpoint 1-1/r by a strictly positive amount. -/
theorem strict_general_endpoint {r d : ℝ} (rank : 2 < r)
    (poly : r*(r+2)*d^2 ≤ (r+2)*(r-2)*d+r) : d < 1-1/r := by
  by_contra! high
  have rp : 0 < r := by linarith
  have diff : 0 ≤ d-(1-1/r) := by linarith
  have identity : r*(r+2)*d^2-(r+2)*(r-2)*d-r =
      (r-2)/r + ((r+2)*r)*(d-(1-1/r)) + (r*(r+2))*(d-(1-1/r))^2 := by
    field_simp [rp.ne'] <;> ring
  have first : 0 < (r-2)/r := div_pos (by linarith) rp
  have second : 0 ≤ ((r+2)*r)*(d-(1-1/r)) := mul_nonneg (by positivity) diff
  have third : 0 ≤ (r*(r+2))*(d-(1-1/r))^2 := by positivity
  linarith only [identity,first,second,third,poly]

end FleetHelpers.OddSimplexDensity
