import SimultaneousOriginalSquareCubeReturn
import SeparatedPhysicalPhaseSteps

open OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A horizon valid for empty as well as nonempty finite frequency
lists, using the same polynomial dimension exponent for both degrees. -/
def originalTaylorHorizon (m Q : ℕ) : ℕ :=
  if m=0 then 1 else
    let L := 8*Q
    let W := (16*m^2*L)*L
    (((2^100*(m+1)*W)^(m+1))^64)^(m+1)

theorem original_square_cube_return_all_ranks (m Q s : ℕ) (qp : 0<Q)
    (degree : s=2 ∨ s=3) (a : Fin m → ℝ) :
    ∃ (r : ℕ) (z : Fin m → ℤ), 0<r ∧ r≤originalTaylorHorizon m Q ∧
      ∀ i, |(r:ℝ)^s*a i-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  by_cases hm : m=0
  · subst m
    exact ⟨1,fun i => i.elim0,by decide,by simp [originalTaylorHorizon],fun i => i.elim0⟩
  obtain ⟨r,rp,rc,z,good⟩ := simultaneous_original_square_cube_return m Q s
    (Nat.pos_of_ne_zero hm) qp degree a
  exact ⟨r,z,rp,by simpa only [originalTaylorHorizon,if_neg hm] using rc,good⟩

/-- One genuine prime-field step controls every character in a list
at square or cube scale. The same step serves every frequency even
when the list itself has polynomially many entries in reciprocal density. -/
theorem sharp_physical_power_rank_step {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a : Fin m → ZMod p) (q : ZMod p) (U s : ℕ) (up : 0<U) (degree : s=2 ∨ s=3) :
    ∃ r : ℕ, 0<r ∧ r≤originalTaylorHorizon m U ∧ ∀ i,
      ‖AddChar.zmodAddEquiv (a i) ((r:ZMod p)^s*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹ := by
  let A (i : Fin m) : ℤ := (a i*q).val
  obtain ⟨r,z,rp,rc,good⟩ := original_square_cube_return_all_ranks m U s up degree
    (fun i => (A i:ℝ)/p)
  refine ⟨r,rp,rc,?_⟩
  intro i
  have exactPhase : a i*((r:ZMod p)^s*q)=((A i*(r:ℤ)^s:ℤ):ZMod p) := by
    simp only [A,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have lens : ((A i*(r:ℤ)^s:ℤ):ℝ)/p-z i=(r:ℝ)^s*((A i:ℝ)/p)-z i := by push_cast; ring
  have near : |((A i*(r:ℤ)^s:ℤ):ℝ)/p-z i|≤(U:ℝ)⁻¹ := by rw [lens]; exact good i
  rw [zmod_character_eq_standard,exactPhase]
  exact (standard_int_phase_displacement _ (z i)).trans
    (mul_le_mul_of_nonneg_left near (by positivity))

/-- The same square step acts in both original physical directions. -/
theorem sharp_physical_square_rank_step {p : ℕ} [Fact p.Prime] (m : ℕ)
    (b : Fin m → ZMod p) (q : ZMod p) (U : ℕ) (up : 0<U) :
    ∃ r : ℕ, 0<r ∧ r≤originalTaylorHorizon m U ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹ := by
  obtain ⟨r,rp,rc,good⟩ := sharp_physical_power_rank_step m b q U 2 up (Or.inl rfl)
  refine ⟨r,rp,rc,fun i => ?_⟩
  have eq : ((r:ZMod p)*b i)*((r:ZMod p)*q)=b i*((r:ZMod p)^2*q) := by ring
  simpa only [zmod_character_eq_standard,eq] using good i

end E138Regularity.PhysicalProbeSampling
