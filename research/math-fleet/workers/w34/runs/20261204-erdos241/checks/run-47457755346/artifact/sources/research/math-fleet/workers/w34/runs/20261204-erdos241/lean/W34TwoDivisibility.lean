import W34TwoHistogram

/-!
# Even multiplicity of squared values implies divisibility by two
-/

open scoped ComplexConjugate BigOperators

namespace W34TwoDivisibility

open W34HallCharacters W34TwoHistogram

theorem two_dvd_sum_of_signed_fiber {ι R : Type*} [CommRing R] [NoZeroDivisors R]
    (T : Finset ι) (f : ι → R) (z : R) (hc : 2 ∣ T.card)
    (hz : ∀ a ∈ T, (f a)^2=z^2) : (2:R) ∣ ∑ a ∈ T, f a := by
  obtain ⟨k,hk⟩ := hc
  have hd : (2:R) ∣ ∑ a ∈ T, (f a-z) := by
    apply Finset.dvd_sum
    intro a ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz a ha) with h | h
    · simp only [h,sub_self,dvd_zero]
    · exact ⟨-z, by rw [h]; ring⟩
  have he : (2:R) ∣ ∑ _a ∈ T, z := by
    refine ⟨(k:R)*z,?_⟩
    rw [Finset.sum_const,nsmul_eq_mul,hk]
    push_cast
    ring
  have h := dvd_add hd he
  simpa only [← Finset.sum_add_distrib,sub_add_cancel] using h

theorem two_dvd_sum_of_even_fibers {ι J R : Type*} [DecidableEq J]
    [CommRing R] [NoZeroDivisors R] (A : Finset ι) (π : ι → J) (f : ι → R)
    (he : ∀ b ∈ A, 2 ∣ (A.filter (fun a => π a=π b)).card)
    (hs : ∀ a b, π a=π b → (f a)^2=(f b)^2) : (2:R) ∣ ∑ a ∈ A, f a := by
  have him (a : ι) (ha : a∈A) : π a ∈ A.image π := Finset.mem_image_of_mem π ha
  rw [← Finset.sum_fiberwise_of_maps_to him f]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  exact two_dvd_sum_of_signed_fiber _ f (f b) (he b hb)
    (fun a ha => hs a b (Finset.mem_filter.mp ha).2)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem two_dvd_amplitudes_of_even_square_fibers (A : Finset G) (χ : AddChar G ℂ)
    (he : ∀ b ∈ A, 2 ∣ (A.filter (fun a => (χ+χ) a=(χ+χ) b)).card) :
    (2:OInt) ∣ amp A χ ∧ (2:OInt) ∣ ampStar A χ := by
  classical
  have hs (a b : G) (hab : (χ+χ) a=(χ+χ) b) : (χ a)^2=(χ b)^2 := by
    simpa only [pow_two,AddChar.add_apply] using hab
  constructor
  · apply two_dvd_sum_of_even_fibers A (χ+χ) (value χ) he
    intro a b hab
    apply emb_injective
    simpa only [map_pow,emb_value] using hs a b hab
  · apply two_dvd_sum_of_even_fibers A (χ+χ) (fun a => value χ (-a)) he
    intro a b hab
    apply emb_injective
    simpa only [map_pow,emb_value,AddChar.map_neg_eq_conj] using congrArg conj (hs a b hab)

end W34TwoDivisibility
