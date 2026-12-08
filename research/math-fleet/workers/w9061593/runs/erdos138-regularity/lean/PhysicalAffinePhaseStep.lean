import SimultaneousAffinePhaseStep
import FreezeAffineFrequencyRows

open OMA.AP4Counting E138Regularity.CubicFreezing

namespace E138Regularity.PhysicalProbeSampling

private theorem standard_int_phase_displacement {p : ℕ} [NeZero p] (u z : ℤ) :
    ‖ZMod.stdAddChar (u:ZMod p)-1‖ ≤ 2*Real.pi*|(u:ℝ)/p-z| := by
  let t := (u:ℝ)/p
  have atT : ZMod.stdAddChar (u:ZMod p)=phase t := by
    rw [ZMod.stdAddChar_coe]
    unfold phase
    dsimp only [t]
    push_cast
    congr 1
    ring
  have shift : phase t=phase (t-z) := by
    simpa only [sub_add_cancel] using ph_add_int (ph:=phase) (fun _ => rfl) (t-z) z
  have est := norm_ph_add_sub (ph:=phase) (fun _ => rfl) 0 (t-z)
  rw [atT,shift]
  simpa only [zero_add,show phase 0=1 by simp [phase]] using est

/-- An actual prime-field step simultaneously controls the intercepts and
the varying slopes of every listed horizontal frequency. Multiplying both
physical coordinates by the same d makes the slope term quadratic in d. -/
theorem physical_affine_phase_step {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (Q : ℕ) (qp : 0<Q) :
    ∃ d : ℕ, 0<d ∧ d≤Q^((2*m+1)*E138Regularity.Higher.simultaneousSquareBudget m+m) ∧
      ∀ i, ‖AddChar.zmodAddEquiv (a i) ((d:ZMod p)*q)-1‖ ≤ 2*Real.pi*(Q:ℝ)⁻¹ ∧
        ‖AddChar.zmodAddEquiv ((d:ZMod p)*b i) ((d:ZMod p)*q)-1‖ ≤ 2*Real.pi*(Q:ℝ)⁻¹ := by
  let A (i : Fin m) : ℤ := (a i*q).val
  let B (i : Fin m) : ℤ := (b i*q).val
  obtain ⟨d,u,w,dp,cap,good⟩ := E138Regularity.Higher.simultaneous_affine_phase_step m
    (fun i => (A i:ℝ)/p) (fun i => (B i:ℝ)/p) Q qp
  refine ⟨d,dp,cap,?_⟩
  intro i
  have lin : a i*((d:ZMod p)*q)=((A i*(d:ℤ):ℤ):ZMod p) := by
    simp only [A,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have quad : ((d:ZMod p)*b i)*((d:ZMod p)*q)=((B i*(d:ℤ)^2:ℤ):ZMod p) := by
    simp only [B,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have first : |((A i*(d:ℤ):ℤ):ℝ)/p-u i| ≤ (Q:ℝ)⁻¹ := by
    have eq : ((A i*(d:ℤ):ℤ):ℝ)/p-u i=(A i:ℝ)/p*d-u i := by push_cast; ring
    rw [eq]
    exact (good i).1
  have second : |((B i*(d:ℤ)^2:ℤ):ℝ)/p-w i| ≤ (Q:ℝ)⁻¹ := by
    have eq : ((B i*(d:ℤ)^2:ℤ):ℝ)/p-w i=(B i:ℝ)/p*(d:ℝ)^2-w i := by push_cast; ring
    rw [eq]
    exact (good i).2
  constructor
  · rw [zmod_character_eq_standard,lin]
    exact (standard_int_phase_displacement _ (u i)).trans (mul_le_mul_of_nonneg_left first (by positivity))
  · rw [zmod_character_eq_standard,quad]
    exact (standard_int_phase_displacement _ (w i)).trans (mul_le_mul_of_nonneg_left second (by positivity))

end E138Regularity.PhysicalProbeSampling
