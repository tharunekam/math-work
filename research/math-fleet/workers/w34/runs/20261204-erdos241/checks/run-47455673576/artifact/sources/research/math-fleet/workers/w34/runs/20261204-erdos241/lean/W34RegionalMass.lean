import W34GroupSigned

/-!
# Signed support inside a specified finite test region

All cardinalities in the mass identities are cast to the integers. The error
between ordered signed-triple mass and twice the number of occupied sites in
a region is at most two times the square of the original set size. This is the
finite input to the macroscopic core-hole formula.
-/

open scoped BigOperators

namespace W34RegionalMass

open W34GroupSigned

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
theorem sum_indicator_inter (I S : Finset G) :
    (∑ x ∈ I, indicator S x) = ((I ∩ S).card : ℤ) := by
  classical
  have hfilter : I.filter (fun x => x ∈ S) = I ∩ S := by
    ext x
    simp
  calc
    _ = ∑ _x ∈ I.filter (fun x => x ∈ S), (1:ℤ) := by
      simp only [Finset.sum_filter, indicator]
    _ = _ := by simp [hfilter]

theorem signed_mass_in_region {A : Finset G} (hB3 : IsB3 A) (I : Finset G) :
    (∑ x ∈ I, ((tripleFiber A x).card : ℤ)) =
      2*((I ∩ signedSupport A).card : ℤ) - ((I ∩ doubledImage A).card : ℤ) +
        (2*(A.card : ℤ)-2)*((I ∩ A).card : ℤ) := by
  simp_rw [signed_fiber_indicator_identity hB3]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_indicator_inter, sum_indicator_inter, sum_indicator_inter]

theorem regional_holes_identity {A : Finset G} (hB3 : IsB3 A) (I : Finset G) :
    2*((I \ signedSupport A).card : ℤ) =
      2*(I.card : ℤ) - (∑ x ∈ I, ((tripleFiber A x).card : ℤ)) -
        ((I ∩ doubledImage A).card : ℤ) + (2*(A.card : ℤ)-2)*((I ∩ A).card : ℤ) := by
  have hc : ((I \ signedSupport A).card : ℤ) + ((I ∩ signedSupport A).card : ℤ) =
      (I.card : ℤ) := by exact_mod_cast Finset.card_sdiff_add_card_inter I (signedSupport A)
  rw [signed_mass_in_region hB3 I]
  linarith

theorem signed_mass_region_error {A : Finset G} (hB3 : IsB3 A) (I : Finset G) :
    |(∑ x ∈ I, ((tripleFiber A x).card : ℤ)) -
      2*((I ∩ signedSupport A).card : ℤ)| ≤ 2*(A.card : ℤ)^2 := by
  rw [signed_mass_in_region hB3 I]
  have hb₀ : 0 ≤ ((I ∩ doubledImage A).card : ℤ) := by positivity
  have hc₀ : 0 ≤ ((I ∩ A).card : ℤ) := by positivity
  have ha₀ : 0 ≤ (A.card : ℤ) := by positivity
  have hb' : (I ∩ doubledImage A).card ≤ (doubledImage A).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [card_doubledImage hB3] at hb'
  have hb : ((I ∩ doubledImage A).card : ℤ) ≤ (A.card : ℤ)^2 := by exact_mod_cast hb'
  have hc' : (I ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hc : ((I ∩ A).card : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast hc'
  by_cases hz : A.card=0
  · have hz' : (A.card : ℤ) = 0 := by exact_mod_cast hz
    rw [hz'] at hb hc
    have hbz : ((I ∩ doubledImage A).card : ℤ) = 0 := by nlinarith
    have hcz : ((I ∩ A).card : ℤ) = 0 := by linarith
    simp [hz', hbz, hcz]
  · have ha₁ : (1:ℤ) ≤ (A.card : ℤ) := by exact_mod_cast (show 1 ≤ A.card by omega)
    have hf : 0 ≤ 2*(A.card : ℤ)-2 := by omega
    have hprod := mul_le_mul_of_nonneg_left hc hf
    have hp0 := mul_nonneg hf hc₀
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (A.card : ℤ)]

end W34RegionalMass
