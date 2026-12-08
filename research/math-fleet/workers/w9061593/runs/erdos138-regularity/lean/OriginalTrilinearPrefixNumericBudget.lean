import ChooseGenuineTrilinearFreezingScales

namespace E138Regularity.PhysicalProbeSampling

/-- The natural integer coefficient multiplying the original cubic
displacement after two local changes of origin. -/
def originalMixedPhaseWeight (t x y s e f : ℕ) := t*x*s^2*f+t*y*s^2*e+t*x*y*s^3

theorem original_mixed_phase_weight_le {t x y s e f T A S E : ℕ}
    (ht : t≤T) (hx : x≤A) (hy : y≤A) (hs : s≤S) (he : e≤E) (hf : f≤E) :
    originalMixedPhaseWeight t x y s e f≤2*T*A*S^2*E+T*A^2*S^3 := by
  have c₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht hx) (Nat.pow_le_pow_left hs 2)) hf
  have c₂ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht hy) (Nat.pow_le_pow_left hs 2)) he
  have c₃ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht hx) hy) (Nat.pow_le_pow_left hs 3)
  unfold originalMixedPhaseWeight
  calc
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add c₁ c₂) c₃
    _ = _ := by ring

/-- Explicit tolerances for all three original Taylor stages leave
strictly less than one unit of Bohr displacement on every actual
height prefix within the stated integer grids. -/
theorem original_trilinear_prefix_numeric_budget (K T A S E : ℕ) (kp : 0<K)
    (tp : 0<T) (ap : 0<A) (sp : 0<S) {k t x y s e f : ℕ}
    (hk : k≤K) (ht : t≤T) (hx : x≤A) (hy : y≤A) (hs : s≤S) (he : e≤E) (hf : f≤E) :
    let N := 2*T*A*S^2*E+T*A^2*S^3
    let u := 64*K
    let v := 128*K*T*A
    let w := 64*K*N
    (k:ℝ)*(2*Real.pi*(u:ℝ)⁻¹+((t*x:ℕ):ℝ)*(2*Real.pi*(v:ℝ)⁻¹)+
      ((t*y:ℕ):ℝ)*(2*Real.pi*(v:ℝ)⁻¹)+((originalMixedPhaseWeight t x y s e f:ℕ):ℝ)*(2*Real.pi*(w:ℝ)⁻¹))≤1 := by
  intro N u v w
  have np : 0<N := by dsimp only [N]; positivity
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have ar : 0<(A:ℝ) := by exact_mod_cast ap
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have kcap : (k:ℝ)≤K := by exact_mod_cast hk
  have xcap : ((t*x:ℕ):ℝ)≤((T*A:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul ht hx
  have ycap : ((t*y:ℕ):ℝ)≤((T*A:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul ht hy
  have wcap : ((originalMixedPhaseWeight t x y s e f:ℕ):ℝ)≤(N:ℝ) := by
    exact_mod_cast original_mixed_phase_weight_le ht hx hy hs he hf
  have positive (n : ℕ) : 0≤2*Real.pi*(n:ℝ)⁻¹ := by positivity
  have total := add_le_add
    (add_le_add (add_le_add (show 2*Real.pi*(u:ℝ)⁻¹≤2*Real.pi*(u:ℝ)⁻¹ from le_rfl) (mul_le_mul_of_nonneg_right xcap (positive v)))
      (mul_le_mul_of_nonneg_right ycap (positive v))) (mul_le_mul_of_nonneg_right wcap (positive w))
  apply (mul_le_mul kcap total (by positivity) kr.le).trans
  calc
    _ = 3*Real.pi/32 := by
      dsimp only [u,v,w]
      push_cast
      field_simp [kr.ne',tr.ne',ar.ne',nr.ne']
      ring
    _ ≤ _ := by linarith only [Real.pi_lt_four]

end E138Regularity.PhysicalProbeSampling
