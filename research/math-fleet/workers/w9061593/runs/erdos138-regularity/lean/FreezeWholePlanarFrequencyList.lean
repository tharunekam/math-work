import PhysicalAffinePhaseStep

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- At any prescribed horizontal position the whole affine scalar list
admits one positive common step. All its horizontal indices and all
vertical prefixes in the resulting rectangle satisfy the unit-radius
Bohr inequalities at once. -/
theorem freeze_whole_planar_frequency_list {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (qn : q≠0) (start J L Q : ℕ) (qp : 0<Q)
    (precision : 2*Real.pi*((L:ℝ)+(J:ℝ)*L) ≤ Q)
    (reserve : Q^((2*m+1)*simultaneousSquareBudget m+m)<p) :
    ∃ d : ℕ, 0<d ∧ d≤Q^((2*m+1)*simultaneousSquareBudget m+m) ∧ (d:ZMod p)*q≠0 ∧
      ∀ i (j : Fin J) (k : Fin L), ‖AddChar.zmodAddEquiv (a i+(start+j.val*d) • b i)
        (k.val • ((d:ZMod p)*q))-1‖ ≤ 1 := by
  let a₀ (i : Fin m) := a i+start • b i
  obtain ⟨d,dp,cap,good⟩ := physical_affine_phase_step m a₀ b q Q qp
  have dn : (d:ZMod p)≠0 := fun zero => (not_le_of_gt (cap.trans_lt reserve))
    (Nat.le_of_dvd dp ((ZMod.natCast_eq_zero_iff d p).mp zero))
  let α (i : Fin m) := AddChar.zmodAddEquiv (a₀ i)
  let β (i : Fin m) := AddChar.zmodAddEquiv ((d:ZMod p)*b i)
  let step := (d:ZMod p)*q
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  have amount : (L:ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+((J:ℝ)*L)*(2*Real.pi*(Q:ℝ)⁻¹) ≤ 1 := by
    calc
      _ = (2*Real.pi*((L:ℝ)+(J:ℝ)*L))/(Q:ℝ) := by ring
      _ ≤ 1 := (div_le_one qr).mpr precision
  have budget (i : Fin m) : (L:ℝ)*‖α i step-1‖+((J:ℝ)*L)*‖β i step-1‖ ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left (good i).1 (by positivity))
      (mul_le_mul_of_nonneg_left (good i).2 (by positivity))).trans amount
  have flat := freeze_all_affine_frequency_rows α β step J L budget
  refine ⟨d,dp,cap,mul_ne_zero dn qn,?_⟩
  intro i j k
  have eq : a i+(start+j.val*d) • b i=a₀ i+j.val • ((d:ZMod p)*b i) := by
    simp only [a₀,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  rw [eq,map_add,map_nsmul]
  exact flat i j k

end E138Regularity.PhysicalProbeSampling
