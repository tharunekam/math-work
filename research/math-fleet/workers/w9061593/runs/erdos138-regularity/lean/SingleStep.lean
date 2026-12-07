import FromInverse

/-! All cyclic-to-integer and endpoint losses for a single registered higher-order
increment, at arbitrary host length satisfying the reciprocal reserve. -/

namespace E138Regularity

open OMA.E138Regularity Finset

theorem trim_length_from_reserve {k d M m : ℕ} (hk : 3 ≤ k) (hd : d+2 ≤ k)
    (hMnat : 1 ≤ M) (reserve : (stepGain k)⁻¹ ≤ stepGain k * (M:ℝ) ^ stepGain k)
    (hlen : chapmanGain k d * (M:ℝ) ^ chapmanGain k d ≤ (m:ℝ)) :
    1 < m ∧ stepGain k * (M:ℝ) ^ stepGain k ≤ ((m-1 : ℕ):ℝ) ∧
      1 ≤ stepGain k * ((m-1 : ℕ):ℝ) := by
  let θ := stepGain k
  let η := chapmanGain k d
  let A := θ * (M:ℝ)^θ
  have hθ : 0 < θ := by dsimp [θ, stepGain]; positivity
  have hgap : 4*θ ≤ η := four_stepGain_le_chapmanGain hk hd
  have hθle : θ ≤ η := by linarith
  have hMreal : (1:ℝ) ≤ M := by exact_mod_cast hMnat
  have reciprocal : 1 ≤ θ⁻¹ := by
    change 1 ≤ (((2:ℝ)^lossExponent k)⁻¹)⁻¹
    rw [inv_inv]
    exact one_le_pow₀ (by norm_num)
  have hA : 1 ≤ A := reciprocal.trans reserve
  have stretch : 4 * A ≤ (m:ℝ) := calc
    4 * A = (4*θ)*(M:ℝ)^θ := by dsimp [A]; ring
    _ ≤ η * (M:ℝ)^η := mul_le_mul hgap
      (Real.rpow_le_rpow_of_exponent_le hMreal hθle)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hθ.le.trans hθle)
    _ ≤ _ := hlen
  have hm2 : (2:ℝ) ≤ m := by linarith
  have hm : 2 ≤ m := by exact_mod_cast hm2
  have castm : (m:ℝ) = ((m-1 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show m = m-1+1 by omega)
  have after : A ≤ ((m-1 : ℕ):ℝ) := by linarith
  refine ⟨by omega, after, ?_⟩
  calc
    1 = θ*θ⁻¹ := (mul_inv_cancel₀ hθ.ne').symm
    _ ≤ θ*((m-1 : ℕ):ℝ) := mul_le_mul_of_nonneg_left (reserve.trans after) hθ.le

/-- Only the even polynomial degrees occur above the three-term case. The two
successive progression lengths share their cube dimension. -/
theorem adjacent_orders {k : ℕ} (hk : 4 ≤ k) :
    ∃ r : ℕ, 0 < r ∧ (k = 2*r+2 ∨ k = 2*r+3) ∧ order k = 2*r+1 := by
  by_cases h : Odd k
  · have h' := h
    obtain ⟨n, hn⟩ := h'
    refine ⟨n-1, by omega, Or.inr (by omega), ?_⟩
    simp only [order, if_pos h]
    omega
  · obtain ⟨n, hn⟩ := (Nat.even_or_odd k).resolve_right h
    refine ⟨n-1, by omega, Or.inl (by omega), ?_⟩
    simp only [order, if_neg h]
    omega

/-- An interval inverse statement implies the registered one-step regularity
increment at every modulus bigger than twice the host length. -/
theorem single_step_of_interval_inverse {k d M P : ℕ} (hk : 4 ≤ k)
    (hs : order k = d+1) (hd : d+2 ≤ k) (hM : 0 < M)
    (reserve : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (lo : 2*M < P+1) (inverse : IntervalInverseAt k d) (ψ : ℕ → Fin 2)
    (large : ¬ cyclicMass (order k) P M ψ <
      ((P+1:ℕ):ℝ)^(order k+1) * tolerance k^(2^order k)) :
    ∃ V : Window M, stepGain k*(M:ℝ)^stepGain k ≤ (V.len:ℝ) ∧
      density ψ M + stepGain k ≤ density (V.colour ψ) V.len := by
  have hlarge := le_of_not_gt large
  rw [mass_eq _ _ _ _ lo, hs] at hlarge
  have base : (M:ℝ) ≤ ((P+1:ℕ):ℝ) := by exact_mod_cast (show M ≤ P+1 by omega)
  have tol : 0 ≤ tolerance k := by unfold tolerance; positivity
  have hcube : (M:ℝ)^(d+2) * tolerance k^(2^(d+1)) ≤ integerCubeMass (d+1) M (balanced ψ M) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base (d+2)) (pow_nonneg tol _)).trans hlarge
  obtain ⟨b,q,m,hq,fit,hlen,hδ⟩ := inverse M hM ψ hcube
  obtain ⟨hm,mlen,budget⟩ := trim_length_from_reserve (by omega : 3 ≤ k) hd hM reserve hlen
  have hθ : 0 ≤ stepGain k := by unfold stepGain; positivity
  have margin : 2*stepGain k ≤ chapmanGain k d := by
    linarith [four_stepGain_le_chapmanGain (by omega : 3 ≤ k) hd]
  obtain ⟨V,hv,hgain⟩ := trim_first ψ hm hq fit hθ margin budget hδ
  exact ⟨V, hv.symm ▸ mlen, hgain⟩

end E138Regularity

#print axioms E138Regularity.adjacent_orders
#print axioms E138Regularity.single_step_of_interval_inverse
