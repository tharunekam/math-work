import PhysicalAffinePhaseStep

open OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A bounded common step for all physical intercept characters of one
horizontal block, at a prescribed first-stage step. -/
theorem physical_linear_rank_step {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a : Fin m → ZMod p) (q : ZMod p) (Q : ℕ) (qp : 0<Q) :
    ∃ d : ℕ, 0<d ∧ d≤Q^m ∧ ∀ i,
      ‖AddChar.zmodAddEquiv (a i) ((d:ZMod p)*q)-1‖ ≤ 2*Real.pi*(Q:ℝ)⁻¹ := by
  let A (i : Fin m) : ℤ := (a i*q).val
  obtain ⟨d,z,dp,cap,good⟩ := simultaneous_linear_rank_bound m (fun i => (A i:ℝ)/p) Q qp
  refine ⟨d,dp,cap,?_⟩
  intro i
  have eq : a i*((d:ZMod p)*q)=((A i*(d:ℤ):ℤ):ZMod p) := by
    simp only [A,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have near : |((A i*(d:ℤ):ℤ):ℝ)/p-z i| ≤ (Q:ℝ)⁻¹ := by
    have eq' : ((A i*(d:ℤ):ℤ):ℝ)/p-z i=(A i:ℝ)/p*d-z i := by push_cast; ring
    rw [eq']
    exact good i
  rw [zmod_character_eq_standard,eq]
  exact (standard_int_phase_displacement _ (z i)).trans (mul_le_mul_of_nonneg_left near (by positivity))

/-- A single coarse step controls every slope independently of horizontal
origins and of any later subdivisions. -/
theorem physical_square_rank_step {p : ℕ} [Fact p.Prime] (m : ℕ)
    (b : Fin m → ZMod p) (q : ZMod p) (U : ℕ) (up : 0<U) :
    ∃ r : ℕ, 0<r ∧ r≤U^simultaneousSquareBudget m ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖ ≤ 2*Real.pi*(U:ℝ)⁻¹ := by
  let B (i : Fin m) : ℤ := (b i*q).val
  obtain ⟨r,z,rp,cap,good⟩ := simultaneous_square_recurrence m (fun i => (B i:ℝ)/p) U up
  refine ⟨r,rp,cap,?_⟩
  intro i
  have eq : ((r:ZMod p)*b i)*((r:ZMod p)*q)=((B i*(r:ℤ)^2:ℤ):ZMod p) := by
    simp only [B,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have near : |((B i*(r:ℤ)^2:ℤ):ℝ)/p-z i| ≤ (U:ℝ)⁻¹ := by
    have eq' : ((B i*(r:ℤ)^2:ℤ):ℝ)/p-z i=(B i:ℝ)/p*(r:ℝ)^2-z i := by push_cast; ring
    rw [eq']
    exact good i
  rw [zmod_character_eq_standard,eq]
  exact (standard_int_phase_displacement _ (z i)).trans (mul_le_mul_of_nonneg_left near (by positivity))

end E138Regularity.PhysicalProbeSampling
