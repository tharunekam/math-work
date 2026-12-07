import WilsonBareActionSmear

namespace W9061591.WilsonSusceptibility
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable def rowMass {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (v : Fin 2 → C.Token) (visible : (Fin 2 → Site (C.period p*C.denominator N)) → Prop)
    (x : Site (C.period p*C.denominator N)) : ℝ := by
  classical
  exact ∑ y, if visible ![x,y] then ‖C.finiteMoment N p v ![x,y]‖ else 0

private theorem sites_per_mesh {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) :
    (C.mesh N)^4*(Fintype.card (Site (C.period p*C.denominator N)) : ℝ)
       = ((C.period p).val : ℝ)^4 := by
  have h := WilsonUV.mesh_cell_sum C N p 1
  have c : Fintype.card (Fin 1 → Site (C.period p*C.denominator N)) =
      Fintype.card (Site (C.period p*C.denominator N)) := by simp
  simpa only [c,Nat.mul_one] using h

theorem smear_le_rowMass {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (v : Fin 2 → C.Token) (t : WilsonFamily.SeparatedTest 2) (K S : ℝ) (hK : 0 ≤ K)
    (visible : (Fin 2 → Site (C.period p*C.denominator N)) → Prop)
    (cover : ∀ z, t (WithLp.toLp 2 fun i => C.place N p (z i)) ≠ 0 → visible z)
    (cap : ∀ x, ‖t x‖ ≤ K) (row : ∀ x, rowMass C N p v visible x ≤ S) :
    ‖C.smear N p v t‖ ≤ (K*((C.period p).val : ℝ)^4) * ((C.mesh N)^4*S) := by
  classical
  let A := Site (C.period p*C.denominator N)
  let F := fun z : Fin 2 → A => t (WithLp.toLp 2 fun i => C.place N p (z i)) * C.finiteMoment N p v z
  let G := fun z : Fin 2 → A => if visible z then ‖C.finiteMoment N p v z‖ else 0
  have term (z : Fin 2 → A) : ‖F z‖ ≤ K * G z := by
    by_cases h : visible z
    · dsimp only [F,G]
      rw [if_pos h,norm_mul]
      exact mul_le_mul_of_nonneg_right (cap _) (norm_nonneg _)
    · have zero : t (WithLp.toLp 2 fun i => C.place N p (z i)) = 0 := by
        by_contra hn
        exact h (cover z hn)
      simp [F,G,zero,h]
  have sG : (∑ z, G z) ≤ (Fintype.card A : ℝ)*S := by
    rw [← (finTwoArrowEquiv A).symm.sum_comp G,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : A, S := Finset.sum_le_sum fun x _ => row x
      _ = _ := by simp
  have sumBound : ‖∑ z, F z‖ ≤ K*((Fintype.card A : ℝ)*S) := by
    calc
      _ ≤ ∑ z, ‖F z‖ := norm_sum_le _ _
      _ ≤ ∑ z, K*G z := Finset.sum_le_sum fun z _ => term z
      _ = K * ∑ z, G z := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left sG hK
  have hp : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  change ‖(C.mesh N : ℂ)^8*(∑ z, F z)‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  calc
    _ ≤ (C.mesh N)^8*(K*((Fintype.card A : ℝ)*S)) :=
      mul_le_mul_of_nonneg_left sumBound (pow_nonneg hp _)
    _ = (K * ((C.mesh N)^4*(Fintype.card A : ℝ))) * ((C.mesh N)^4*S) := by ring
    _ = _ := by rw [sites_per_mesh]

theorem fixed_volume_vanishes {g : GaugeGroup} (C : WilsonFamily g) (p : ℕ)
    (v : Fin 2 → C.Token) (t : WilsonFamily.SeparatedTest 2)
    (visible : ∀ N, (Fin 2 → Site (C.period p*C.denominator N)) → Prop)
    (cover : ∀ N z, t (WithLp.toLp 2 fun i => C.place N p (z i)) ≠ 0 → visible N z)
    (S : ℕ → ℝ) (row : ∀ N x, rowMass C N p v (visible N) x ≤ S N)
    (subextensive : Tendsto (fun N => (C.mesh N)^4*S N) atTop (𝓝 0)) :
    Tendsto (fun N => C.smear N p v t) atTop (𝓝 0) := by
  obtain ⟨K,cap⟩ := (map_continuous t).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport t)
  have hK := (norm_nonneg _).trans (cap 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun N => smear_le_rowMass C N p v t K (S N) hK (visible N) (cover N) cap (row N))
  simpa only [mul_zero] using subextensive.const_mul (K*((C.period p).val : ℝ)^4)

end W9061591.WilsonSusceptibility
