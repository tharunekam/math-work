import GenuineTemplatePeriodsSurviveHoles

open Finset Classical OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators
namespace E138Regularity.PhysicalProbeSampling

/-- The normalized additive energy of a true set lies between the fourth
and third powers of its physical density. -/
theorem true_row_fourth_between_density_powers {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p)) :
    (density D)^4≤quadraticEnergy (OMA.AP4Counting.indicator D) ∧
      quadraticEnergy (OMA.AP4Counting.indicator D)≤(density D)^3 := by
  classical
  let f := OMA.AP4Counting.indicator D
  constructor
  · let z := originalSpectrum f
    have energy : (∑ χ : AddChar (ZMod p) ℂ,(z χ)^2)=quadraticEnergy f := (quadraticEnergy_eq_fourier _).symm
    have zero : z 0=(density D)^2 := original_spectrum_zero _
    have one := Finset.single_le_sum (f:=fun χ => (z χ)^2) (fun _ _ => sq_nonneg _)
      (mem_univ (0 : AddChar (ZMod p) ℂ))
    rw [energy,zero] at one
    nlinarith only [one]
  · let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
      { toFun := fun t => (t.1,t.1+t.2.1,t.1+t.2.2)
        invFun := fun t => (t.1,t.2.1-t.1,t.2.2-t.1)
        left_inv := by rintro ⟨x,y,z⟩; apply Prod.ext rfl; apply Prod.ext <;> dsimp <;> abel
        right_inv := by rintro ⟨x,y,z⟩; apply Prod.ext rfl; apply Prod.ext <;> dsimp <;> abel }
    have nn (x : ZMod p) : 0≤f x := (indicator_bounds D x).1
    calc
      _ ≤ 𝔼 t : ZMod p × ZMod p × ZMod p, f t.1*f (t.1+t.2.1)*f (t.1+t.2.2) := by
        apply Finset.expect_le_expect
        intro t _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (indicator_bounds D (t.1+t.2.1+t.2.2)).2
          (mul_nonneg (mul_nonneg (nn t.1) (nn (t.1+t.2.1))) (nn (t.1+t.2.2)))
      _ = 𝔼 t : ZMod p × ZMod p × ZMod p, f t.1*f t.2.1*f t.2.2 := Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ = 𝔼 x : ZMod p, 𝔼 t : ZMod p × ZMod p, f x*f t.1*f t.2 := real_expect_pair _
      _ = 𝔼 x : ZMod p, 𝔼 y : ZMod p, 𝔼 z : ZMod p, f x*f y*f z :=
        Finset.expect_congr rfl (fun x _ => real_expect_pair (fun y z => f x*f y*f z))
      _ = _ := by
        simp only [← Finset.mul_expect,← Finset.expect_mul]
        change ((density D)*(density D))*(density D)=(density D)^3
        ring

/-- A practically checkable hypothesis only on the number of holes in the
original template suffices to preserve each witnessed physical period. -/
theorem genuine_period_of_small_hole_density {p : ℕ} [Fact p.Prime] (D A : Finset (ZMod p))
    (sub : A⊆D) (positive : 0<density D)
    (holes : 4096*(density (D \ A))^3≤(density D)^4)
    (t : ZMod p) (close : ∀ χ : AddChar (ZMod p) ℂ,
      (density D)^3/16≤originalSpectrum (OMA.AP4Counting.indicator D) χ → 3/4≤(χ t).re) :
    ∃ witness : FiberQuad (A : Set (ZMod p)), witness.input=t := by
  have high := (true_row_fourth_between_density_powers D).1
  have low := (true_row_fourth_between_density_powers (D \ A)).2
  apply genuine_period_survives_physical_holes D A sub
    ((pow_pos positive 4).trans_le high) _ t close
  linarith only [holes,low,high]

end E138Regularity.PhysicalProbeSampling
