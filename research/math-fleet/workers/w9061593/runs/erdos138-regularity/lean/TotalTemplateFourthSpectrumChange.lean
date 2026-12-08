import PhysicalFourierHoleHolder

open Finset
open scoped BigOperators
namespace E138Regularity.PhysicalProbeSampling

/-- Delete an additive-energy-small hole from a template. The absolute
change in the full fourth-power spectrum has no frequency-count loss. -/
theorem total_template_fourth_spectrum_change {I : Type*} (T : Finset I)
    (a b hole : I → ℝ) (J : ℝ) (jp : 0≤J)
    (nnA : ∀ i∈T,0≤a i) (nnB : ∀ i∈T,0≤b i)
    (reverseTriangle : ∀ i∈T,|a i-b i|≤hole i)
    (small : (∑ i∈T,(hole i)^4)≤J/4096)
    (ha : (∑ i∈T,(a i)^4)≤J) (hb : (∑ i∈T,(b i)^4)≤J) :
    (∑ i∈T,|(a i)^4-(b i)^4|)≤J/2 := by
  have point (i : I) (hi : i∈T) : |(a i)^4-(b i)^4| ≤
      (hole i*a i)*(a i*a i)+(hole i*a i)*(a i*b i)+
      (hole i*b i)*(a i*b i)+(hole i*b i)*(b i*b i) := by
    have an := nnA i hi
    have bn := nnB i hi
    let v := (a i)^3+(a i)^2*b i+a i*(b i)^2+(b i)^3
    have vp : 0≤v := by dsimp [v]; positivity
    have factor : (a i)^4-(b i)^4=(a i-b i)*v := by dsimp [v]; ring
    rw [factor,abs_mul,abs_of_nonneg vp]
    calc
      _ ≤ hole i*v := mul_le_mul_of_nonneg_right (reverseTriangle i hi) vp
      _ = _ := by dsimp [v]; ring
  have bound := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at bound
  linarith only [bound,one_true_hole_fourier_cost T hole a a a J jp small ha ha ha,
    one_true_hole_fourier_cost T hole a a b J jp small ha ha hb,
    one_true_hole_fourier_cost T hole b a b J jp small hb ha hb,
    one_true_hole_fourier_cost T hole b b b J jp small hb hb hb]

end E138Regularity.PhysicalProbeSampling
