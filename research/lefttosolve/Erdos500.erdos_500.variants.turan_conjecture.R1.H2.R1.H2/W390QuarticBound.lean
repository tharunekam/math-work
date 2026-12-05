import W390ObstructionScale

/-! A uniform upper bound on the density threshold of any simultaneous-removal
modulus. No monotonicity or continuity of the threshold is required. -/

namespace W390ObstructionScale

private theorem fourth_power_near_one (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t)^4 ≤ 1+15*t := by
  have h2 : t*t ≤ t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 ht
  have h3 : t*(t*t) ≤ t := (mul_le_mul_of_nonneg_left h2 ht).trans h2
  have h4 : t*(t*(t*t)) ≤ t := (mul_le_mul_of_nonneg_left h3 ht).trans h2
  nlinarith only [h2, h3, h4]

private theorem profile_cube (x : ℝ) (hx : 2 ≤ x) :
    (4+5*x)^3 ≤ 125*(x+4)*x^2 := by
  nlinarith only [sq_nonneg (x-2), hx]

/-- Reciprocal scales of adjacent integers approximate the quartic profile. -/
private theorem adjacent_scale (m : ℕ) (hm : 5 ≤ m) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (lo : (m : ℝ)+4 < 6/(125*η)) (hi : 6/(125*η) ≤ (m : ℝ)+5) :
    δ/η^4 ≤ (390625/54 : ℝ)*(1+15*(5/(m : ℝ))) := by
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0 : ℝ) < m := by linarith
  have den : 0 < 125*η := by positivity
  have hlo := (lt_div_iff₀ den).mp lo
  have hup := (div_le_iff₀ den).mp hi
  have cube := mul_le_mul_of_nonneg_left (profile_cube m (by linarith)) hη.le
  have step := mul_lt_mul_of_pos_right hlo (pow_pos mpos 2)
  have edit : η*(4+5*(m : ℝ))^3 < 6*(m : ℝ)^2 := by nlinarith only [cube, step]
  have hexact : ((4*1+5*m : ℕ) : ℝ) = 4+5*(m : ℝ) := by norm_num
  have raw := necessary_profile 1 m (by decide) (by omega) η δ hη.le hδ valid (by
    simpa only [hexact, Nat.cast_one, mul_one] using edit)
  have bad : δ*(4+5*(m : ℝ))^4 ≤ 24 := by
    simpa only [hexact, Nat.cast_one, one_pow, mul_one] using raw
  have dBound : δ ≤ 24/(5*(m : ℝ))^4 := by
    apply (le_div_iff₀ (by positivity)).2
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 5*(m : ℝ))
        (by linarith : 5*(m : ℝ) ≤ 4+5*(m : ℝ)) 4) hδ).trans bad
  have ηBound : 6/(125*((m : ℝ)+5)) ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hup]
  have close : 5/(m : ℝ) ≤ 1 := (div_le_iff₀ mpos).2 (by simpa using hm5)
  calc
    δ/η^4 ≤ (24/(5*(m : ℝ))^4)/η^4 :=
      div_le_div_of_nonneg_right dBound (by positivity)
    _ ≤ (24/(5*(m : ℝ))^4)/(6/(125*((m : ℝ)+5)))^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) ηBound 4)
    _ = (390625/54 : ℝ)*(1+5/(m : ℝ))^4 := by
      have plus : (m : ℝ)+5 ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fourth_power_near_one _ (by positivity) close) (by norm_num)

/-- Uniform right-hand limsup estimate, quantified over every admissible
nonnegative threshold at each positive edit tolerance. -/
theorem quartic_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ η δ : ℝ, 0 < η → η < radius → 0 ≤ δ →
      ValidAt η δ → δ/η^4 < 390625/54 + ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((390625/54 : ℝ)*75/ε)
  let K := j+5
  have hK : 5 ≤ K := by dsimp [K]; omega
  refine ⟨6/(125*((K : ℝ)+6)), by positivity, ?_⟩
  intro η δ hη hsmall hδ valid
  let x : ℝ := 6/(125*η)
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have large : (K : ℝ)+6 < x := by
    apply (lt_div_iff₀ (by positivity : 0 < 125*η)).2
    have small := (lt_div_iff₀ (by positivity : 0 < 125*((K : ℝ)+6))).mp hsmall
    nlinarith only [small]
  let T := ⌈x⌉₊
  have lower : x ≤ (T : ℝ) := Nat.le_ceil _
  have upper : (T : ℝ) < x+1 := Nat.ceil_lt_add_one x0
  have hT : K+6 ≤ T := by exact_mod_cast (show (K : ℝ)+6 ≤ (T : ℝ) from large.le.trans lower)
  let m := T-5
  have hmT : m+5 = T := by dsimp [m]; omega
  have hKm : K ≤ m := by omega
  have hm5 : 5 ≤ m := hK.trans hKm
  have mpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmTR : (m : ℝ)+5 = T := by exact_mod_cast hmT
  have lo : (m : ℝ)+4 < x := by linarith only [upper, hmTR]
  have hi : x ≤ (m : ℝ)+5 := by linarith only [lower, hmTR]
  have estimate := adjacent_scale m hm5 η δ hη hδ valid lo hi
  have hjm : (j : ℝ) ≤ m := by
    exact_mod_cast (show j ≤ m by dsimp [K] at hKm; omega)
  have slack := (div_lt_iff₀ hε).mp (hj.trans_le hjm)
  apply estimate.trans_lt
  have err : (390625/54 : ℝ)*75/(m : ℝ) < ε :=
    (div_lt_iff₀ mpos).2 (by simpa only [mul_comm ε (m : ℝ)] using slack)
  calc
    (390625/54 : ℝ)*(1+15*(5/(m : ℝ))) =
        390625/54 + (390625/54 : ℝ)*75/(m : ℝ) := by ring
    _ < _ := by linarith only [err]

/-- Every valid, possibly nonmonotone choice of thresholds has right-hand
limsup of its quartic ratio at most 390625/54. -/
theorem quartic_bound (δ : ℝ → ℝ) (nonneg : ∀ η > 0, 0 ≤ δ η)
    (valid : ∀ η > 0, ValidAt η (δ η)) :
    ∀ ε > (0 : ℝ), ∃ radius : ℝ, 0 < radius ∧
      ∀ η : ℝ, 0 < η → η < radius → δ η / η^4 < 390625/54 + ε := by
  intro ε hε
  obtain ⟨radius, pos, h⟩ := quartic_threshold ε hε
  exact ⟨radius, pos, fun η hη small => h η (δ η) hη small (nonneg η hη) (valid η hη)⟩

end W390ObstructionScale
