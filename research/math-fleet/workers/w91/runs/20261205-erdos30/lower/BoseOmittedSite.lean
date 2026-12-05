import BoseOneOmission

namespace W91.BoseOmittedSite

open Polynomial W91.BoseCriticalMoment W91.BoseOneOmission

noncomputable section

variable {E : Type*} [Field E]

/-- Every subset of size n in range (n+1) omits a unique index. -/
theorem sum_omitted_site {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Finset ℕ → A) :
    ∑ t ∈ (Finset.range (n+1)).powersetCard n, f t =
    ∑ i ∈ Finset.range (n+1), f ((Finset.range (n+1)).erase i) := by
  classical
  let S := Finset.range (n+1)
  have hc : S.card=n+1 := Finset.card_range _
  have hinj : Set.InjOn (fun i => S.erase i) (S : Set ℕ) := by
    intro i hi j _ he
    by_contra hne
    have hh : i∈S.erase j := Finset.mem_erase.mpr ⟨hne,hi⟩
    rw [← he] at hh
    exact Finset.notMem_erase i S hh
  have hsub : S.image (fun i => S.erase i) ⊆ S.powersetCard n := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hi,hc]; omega⟩
  have hcard : (n+1).choose n=n+1 := by
    simpa using Nat.choose_symm (show 1≤n+1 by omega)
  have he : S.image (fun i => S.erase i)=S.powersetCard n := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_powersetCard,Finset.card_image_of_injOn hinj,hc,hcard]
  change ∑ t ∈ S.powersetCard n, f t = ∑ i ∈ S, f (S.erase i)
  rw [← he,Finset.sum_image hinj]

/-- One linear factor at each remaining site, indexed by the conjugate
ratio y/x. The scalar is independent of the coefficient being extracted. -/
theorem active_normalize (x y : E) (hx : x≠0) (t : Finset ℕ) (r : ℕ) :
    (active x y t).coeff r =
    (∏ i ∈ t, -(x^i))*(∏ i ∈ t, (1+C ((y/x)^i)*X : Polynomial E)).coeff r := by
  classical
  have hfactor (i : ℕ) :
      (-C (x^i)-C (y^i)*X) = C (-(x^i))*(1+C ((y/x)^i)*X) := by
    have h : x^i*(y/x)^i=y^i := by
      rw [← mul_pow,mul_comm x (y/x),div_mul_cancel₀ y hx]
    have hh := congrArg (C : E→Polynomial E) h
    rw [map_mul] at hh
    rw [map_neg]
    linear_combination X*hh
  simp only [active,hfactor,Finset.prod_mul_distrib,← map_prod,coeff_C_mul]

/-- Explicit one-omission formula in the units used for the four-node
Hermite evaluation. -/
theorem normalized_critical_coefficient (x y : E) (hx : x≠0) (r : ℕ) (hr : 2≤r) :
    (windowPoly x y (r+1) (2*r+1)).coeff (r*(r+2)) =
    ∑ i ∈ Finset.range (2*r+1),
      (∏ j ∈ (Finset.range (2*r+1)).erase i, -(x^j)) *
      (∏ j ∈ (Finset.range (2*r+1)).erase i, (1+C ((y/x)^j)*X : Polynomial E)).coeff r := by
  rw [critical_coefficient_one_omission x y r hr,sum_omitted_site]
  apply Finset.sum_congr rfl
  intro i _
  exact active_normalize x y hx _ r

end

end W91.BoseOmittedSite
