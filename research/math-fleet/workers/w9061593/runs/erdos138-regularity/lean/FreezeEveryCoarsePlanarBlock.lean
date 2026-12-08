import SeparatedPhysicalPhaseSteps

open OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- All coarse horizontal blocks use the same residue step r. Each block
chooses only one bounded refinement d, which freezes every listed
frequency over the entire block and all vertical prefixes. This order
allows disjoint residue partitions after each choice of step. -/
theorem freeze_every_coarse_planar_block_of_curvature {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (Q U T L K : ℕ) (qp : 0<Q)
    (supply : ∃ r : ℕ, 0<r ∧ r≤K ∧ ∀ i,
      ‖AddChar.zmodAddEquiv ((r:ZMod p)*b i) ((r:ZMod p)*q)-1‖≤2*Real.pi*(U:ℝ)⁻¹)
    (budget : (L:ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+((T:ℝ)*L)*((Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹))≤1) :
    ∃ r : ℕ, 0<r ∧ r≤K ∧
      ∀ start : ℕ, ∃ d : ℕ, 0<d ∧ d≤Q^m ∧
        ∀ i (t : Fin T) (k : Fin L),
          ‖AddChar.zmodAddEquiv (a i+(start+t.val*r) • b i)
            (k.val • ((d:ZMod p)*((r:ZMod p)*q)))-1‖ ≤ 1 := by
  obtain ⟨r,rp,rc,curvature⟩ := supply
  refine ⟨r,rp,rc,?_⟩
  intro start
  let a₀ (i : Fin m) := a i+start • b i
  let q₀ := (r:ZMod p)*q
  obtain ⟨d,dp,dc,linear⟩ := physical_linear_rank_step m a₀ q₀ Q qp
  let α (i : Fin m) := AddChar.zmodAddEquiv (a₀ i)
  let β (i : Fin m) := AddChar.zmodAddEquiv ((r:ZMod p)*b i)
  let step := (d:ZMod p)*q₀
  have slope (i : Fin m) : ‖β i step-1‖ ≤ (Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹) := by
    calc
      _ = ‖β i (d • q₀)-1‖ := by simp only [step,nsmul_eq_mul]
      _ ≤ (d:ℝ)*‖β i q₀-1‖ := character_nsmul_distance (β i) q₀ d
      _ ≤ (Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹) :=
        mul_le_mul (by exact_mod_cast dc) (curvature i) (norm_nonneg _) (by positivity)
  have small (i : Fin m) : (L:ℝ)*‖α i step-1‖+((T:ℝ)*L)*‖β i step-1‖ ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left (linear i) (by positivity))
      (mul_le_mul_of_nonneg_left (slope i) (by positivity))).trans budget
  have allSmall := freeze_all_affine_frequency_rows α β step T L small
  refine ⟨d,dp,dc,?_⟩
  intro i t k
  have eq : a i+(start+t.val*r) • b i=a₀ i+t.val • ((r:ZMod p)*b i) := by
    simp only [a₀,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  rw [eq,map_add,map_nsmul]
  exact allSmall i t k

/-- All coarse horizontal blocks use the same residue step r. Each block
chooses only one bounded refinement d, which freezes every listed
frequency over the entire block and all vertical prefixes. This order
allows disjoint residue partitions after each choice of step. -/
theorem freeze_every_coarse_planar_block {p : ℕ} [Fact p.Prime] (m : ℕ)
    (a b : Fin m → ZMod p) (q : ZMod p) (Q U T L : ℕ) (qp : 0<Q) (up : 0<U)
    (budget : (L:ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+((T:ℝ)*L)*((Q:ℝ)^m*(2*Real.pi*(U:ℝ)⁻¹))≤1) :
    ∃ r : ℕ, 0<r ∧ r≤U^simultaneousSquareBudget m ∧
      ∀ start : ℕ, ∃ d : ℕ, 0<d ∧ d≤Q^m ∧
        ∀ i (t : Fin T) (k : Fin L),
          ‖AddChar.zmodAddEquiv (a i+(start+t.val*r) • b i)
            (k.val • ((d:ZMod p)*((r:ZMod p)*q)))-1‖ ≤ 1 := by
  exact freeze_every_coarse_planar_block_of_curvature m a b q Q U T L
    (U^simultaneousSquareBudget m) qp (physical_square_rank_step m b q U up) budget

end E138Regularity.PhysicalProbeSampling
