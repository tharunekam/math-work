import ActualOriginalFourierWordWeights

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

noncomputable def originalDirichletMean (L : ℕ) (θ : ℝ) : ℂ :=
  (L:ℂ)⁻¹*∑ i : Fin L, recurPhase ((i.val:ℝ)*θ)

theorem norm_original_dirichlet_mean (L : ℕ) (lp : 0<L) (θ : ℝ) :
    ‖originalDirichletMean L θ‖≤1 := by
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have cap : ‖∑ i : Fin L, recurPhase ((i.val:ℝ)*θ)‖≤L := calc
    _ ≤ ∑ i : Fin L, ‖recurPhase ((i.val:ℝ)*θ)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_recurPhase]
  rw [originalDirichletMean,norm_mul,norm_inv,Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_left cap (inv_nonneg.mpr lr.le)
  simpa only [inv_mul_cancel₀ lr.ne'] using h

theorem norm_original_dirichlet_mean_away (L Q : ℕ) (lp : 0<L) (qp : 0<Q) (θ : ℝ)
    (far : (2*(Q:ℝ))⁻¹≤|θ-(round θ:ℝ)|) : ‖originalDirichletMean L θ‖≤(Q:ℝ)/L := by
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have eq : (2*((2*(Q:ℝ))⁻¹))⁻¹=Q := by field_simp [qr.ne']
  have tail := geom_phase_le (t:=θ) (δ:=(2*(Q:ℝ))⁻¹) (by positivity) far L
  rw [eq] at tail
  have mean : (∑ i : Fin L, recurPhase ((i.val:ℝ)*θ))=
      ∑ i ∈ range L, recurPhase ((i:ℝ)*θ) := Fin.sum_univ_eq_sum_range _ _
  rw [originalDirichletMean,norm_mul,norm_inv,Complex.norm_natCast,mean,div_eq_mul_inv,mul_comm (Q:ℝ)]
  exact mul_le_mul_of_nonneg_left tail (inv_nonneg.mpr lr.le)

/-- Multiplying the true finite word expansions across all original
coordinates gives an ambient mode which has one bounded integer
frequency in each coordinate, uniformly throughout the rank descent. -/
theorem actual_ambient_word_expansion (d m L : ℕ) (mp : 0<m) (lp : 0<L) (θ : Fin d → ℝ) :
    let w := originalFourierWordWeight m L mp lp
    (∏ i, (originalDirichletMean L (θ i))^m)=
      ∑ x : Fin d → Fin (m*L), ((∏ i, w (x i):ℝ):ℂ)*
        recurPhase (∑ i, ((x i).val:ℝ)*θ i) := by
  classical
  intro w
  have each (i : Fin d) : (originalDirichletMean L (θ i))^m=
      ∑ j : Fin (m*L), (w j:ℂ)*recurPhase ((j.val:ℝ)*θ i) :=
    actual_original_fourier_word_expansion m L mp lp (θ i)
  simp_rw [each]
  rw [Fintype.prod_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib,Complex.ofReal_prod,actual_original_phase_sum_product]

end E138Regularity.Higher
