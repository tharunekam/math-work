import coordinates.AffineFactor
import coordinates.Coordinates
import assembly.NormalEquations

namespace MobiusAlignment

open scoped BigOperators

theorem affineObstruction_eq_zero_of_moments {K : Type*} [Field K] {n : ℕ}
    (x y : Fin n → K) (a b : K)
    (h : ((∑ i, (a+b*x i-y i)) = 0 ∧ (∑ i, (a+b*x i-y i)*x i) = 0 ∧
      (∑ i, (a+b*x i-y i)*x i^2) = 0)) : affineObstruction x y = 0 := by
  obtain ⟨h0,h1,h2⟩ := (residual_moments_iff x y a b).1 h
  simp only [Fintype.card_fin] at h0
  have hfirst : (n : K) * (∑ i, y i * x i) - (∑ i, y i) * (∑ i, x i) =
      b * ((n : K) * (∑ i, x i^2) - (∑ i, x i)^2) := by
    linear_combination (∑ i, x i) * h0 - (n : K) * h1
  have hsecond : (n : K) * (∑ i, y i * x i^2) - (∑ i, y i) * (∑ i, x i^2) =
      b * ((n : K) * (∑ i, x i^3) - (∑ i, x i) * (∑ i, x i^2)) := by
    linear_combination (∑ i, x i^2) * h0 - (n : K) * h2
  unfold affineObstruction
  rw [hfirst,hsecond]
  ring

theorem noAffine_of_affineFactor_eval_ne_zero {n : ℕ} {x y : Fin n → ℝ}
    (hF : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) (a b : ℂ) :
    ¬ OMA.S_arxiv_2402_00648.coordAffineEquations x y a b := by
  rintro ⟨_, h0, h1, h2⟩
  have he := affineObstruction_eq_zero_of_moments
    (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) a b ⟨h0,h1,h2⟩
  have hmap := map_affineObstruction Complex.ofRealHom x y
  simp only [Complex.ofRealHom_eq_coe] at hmap
  rw [← hmap] at he
  apply hF
  rw [eval_affineFactor]
  exact Complex.ofReal_eq_zero.mp he

end MobiusAlignment
