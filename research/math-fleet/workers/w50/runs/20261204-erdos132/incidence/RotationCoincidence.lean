import RotationExceptions

namespace Erdos132.RotationExceptions

open scoped Classical ComplexConjugate

/-- The real constant and complex coefficient determining a rotating squared length. -/
noncomputable def energy (a b : ℂ) : ℝ := ‖a‖^2+‖b‖^2

noncomputable def coefficient (a b : ℂ) : ℂ := b*conj a

private theorem expanded (a b u : ℂ) (hu : ‖u‖=1) :
    ‖a-u*b‖^2 = energy a b-2*(u*coefficient a b).re := by
  simpa only [energy,coefficient,mul_assoc] using rotate_norm_sq a b u hu

private theorem same_equation {a b c d u : ℂ} (hu : ‖u‖=1)
    (h : ‖a-u*b‖=‖c-u*d‖) :
    energy a b-2*(u*coefficient a b).re=energy c d-2*(u*coefficient c d).re := by
  calc
    _ = ‖a-u*b‖^2 := (expanded a b u hu).symm
    _ = ‖c-u*d‖^2 := congrArg (fun t : ℝ => t^2) h
    _ = _ := expanded c d u hu

/-- The rotating length is determined at every phase by its values at 1, -1 and I. -/
theorem invariants_of_three {a b c d : ℂ}
    (one : ‖a-(1:ℂ)*b‖=‖c-(1:ℂ)*d‖)
    (minus : ‖a-(-1:ℂ)*b‖=‖c-(-1:ℂ)*d‖)
    (quarter : ‖a-Complex.I*b‖=‖c-Complex.I*d‖) :
    energy a b=energy c d ∧ coefficient a b=coefficient c d := by
  have hp := same_equation (by simp : ‖(1:ℂ)‖=1) one
  have hm := same_equation (by simp : ‖(-1:ℂ)‖=1) minus
  have hi := same_equation (by simp : ‖Complex.I‖=1) quarter
  simp only [one_mul] at hp
  simp only [neg_one_mul,Complex.neg_re] at hm
  simp only [Complex.I_mul_re] at hi
  have eqE : energy a b=energy c d := by linarith only [hp,hm]
  refine ⟨eqE,Complex.ext ?_ ?_⟩
  · linarith only [hp,eqE]
  · linarith only [hi,eqE]

/-- Full classification of two cross edges whose length functions agree identically. -/
theorem same_at_all_iff {a b c d : ℂ} :
    (∀ u : ℂ, ‖u‖=1 → ‖a-u*b‖=‖c-u*d‖) ↔
      energy a b=energy c d ∧ coefficient a b=coefficient c d := by
  constructor
  · intro h
    exact invariants_of_three (h 1 (by simp)) (h (-1) (by simp)) (h Complex.I (by simp))
  · rintro ⟨he,hc⟩ u hu
    have eqsq : ‖a-u*b‖^2=‖c-u*d‖^2 := by
      rw [expanded a b u hu,expanded c d u hu,he,hc]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eqsq

/-- Two edges with different invariants agree on at most two rotations, including
the case when neither endpoint is shared. No site is required to be nonzero. -/
theorem different_cover {a b c d : ℂ}
    (different : ¬(energy a b=energy c d ∧ coefficient a b=coefficient c d)) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧
        {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖c-u*d‖} ⊆ (F : Set ℂ) := by
  classical
  by_cases hc : coefficient a b=coefficient c d
  · refine ⟨∅,by simp,?_⟩
    rintro u ⟨hu,eq⟩
    have H := same_equation hu eq
    rw [hc] at H
    exact (different ⟨by linarith only [H],hc⟩).elim
  · obtain ⟨F,small,cover⟩ := projection_cover (sub_ne_zero.mpr hc)
      ((energy a b-energy c d)/2)
    refine ⟨F,small,?_⟩
    rintro u ⟨hu,eq⟩
    apply cover
    refine ⟨hu,?_⟩
    have H := same_equation hu eq
    rw [mul_sub,Complex.sub_re]
    linarith only [H]

theorem different_finite {a b c d : ℂ}
    (different : ¬(energy a b=energy c d ∧ coefficient a b=coefficient c d)) :
    {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖c-u*d‖}.Finite := by
  obtain ⟨F,_,h⟩ := different_cover different
  exact F.finite_toSet.subset h

end Erdos132.RotationExceptions

#print axioms Erdos132.RotationExceptions.invariants_of_three
#print axioms Erdos132.RotationExceptions.same_at_all_iff
#print axioms Erdos132.RotationExceptions.different_cover
#print axioms Erdos132.RotationExceptions.different_finite
