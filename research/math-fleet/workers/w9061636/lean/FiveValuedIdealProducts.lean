import FiveFractionalDivisorOrder
import Mathlib.RingTheory.Ideal.Operations

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R L : Type*} [CommRing R] [Field L]

/-- The valuation threshold is an actual ideal when every source
element is regular at the chosen place. -/
def valuationIdeal (ν : AddValuation L (WithTop ℤ)) (j : R →+* L)
    (regular : ∀ a : R, 0 ≤ ν (j a)) (n : ℤ) : Ideal R where
  carrier := {a | (n : WithTop ℤ) ≤ ν (j a)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (n : WithTop ℤ) ≤ ν (j (a + b))
    rw [map_add]
    exact ν.map_le_add ha hb
  smul_mem' := by
    intro a b hb
    change (n : WithTop ℤ) ≤ ν (j (a * b))
    rw [map_mul, ν.map_mul]
    simpa only [zero_add] using add_le_add (regular a) hb

theorem valuation_ideal_product_bound
    (ν : AddValuation L (WithTop ℤ)) (j : R →+* L)
    (regular : ∀ a : R, 0 ≤ ν (j a))
    {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (n : ι → ℤ)
    (bounds : ∀ i ∈ s, I i ≤ valuationIdeal ν j regular (n i)) :
    (∏ i ∈ s, I i) ≤ valuationIdeal ν j regular (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      intro a _
      exact regular a
  | @insert i s absent ih =>
      rw [Finset.prod_insert absent, Finset.sum_insert absent]
      refine Ideal.mul_le.mpr ?_
      intro a ha b hb
      have first := bounds i (by simp) ha
      have rest := ih (fun t member => bounds t (by simp [member])) hb
      change ((n i + ∑ t ∈ s, n t : ℤ) : WithTop ℤ) ≤ ν (j (a * b))
      rw [map_mul, ν.map_mul, WithTop.coe_add]
      exact add_le_add first rest

private theorem valuation_product_value
    (ν : AddValuation L (WithTop ℤ)) (j : R →+* L)
    {ι : Type*} (s : Finset ι) (a : ι → R) (n : ι → ℤ)
    (values : ∀ i ∈ s, ν (j (a i)) = (n i : WithTop ℤ)) :
    ν (j (∏ i ∈ s, a i)) = ((∑ i ∈ s, n i : ℤ) : WithTop ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s absent ih =>
      rw [Finset.prod_insert absent, Finset.sum_insert absent, map_mul, ν.map_mul,
        values i (by simp), ih (fun t member => values t (by simp [member])),
        WithTop.coe_add]

/-- A principal product of two-generated ideals has valuation equal
to the sum of the actual minimum generator valuations. -/
theorem principal_pair_product_value
    (ν : AddValuation L (WithTop ℤ)) (j : R →+* L)
    (regular : ∀ a : R, 0 ≤ ν (j a))
    {ι : Type*} [Fintype ι] (z t : ι → R) (a b : ι → ℤ)
    (valuesZ : ∀ i, ν (j (z i)) = (a i : WithTop ℤ))
    (valuesT : ∀ i, ν (j (t i)) = (b i : WithTop ℤ))
    (f : R)
    (principal : (∏ i, (Ideal.span {z i} ⊔ Ideal.span {t i})) = Ideal.span {f}) :
    ν (j f) = ((∑ i, min (a i) (b i) : ℤ) : WithTop ℤ) := by
  classical
  let I (i : ι) : Ideal R := Ideal.span {z i} ⊔ Ideal.span {t i}
  let n (i : ι) : ℤ := min (a i) (b i)
  have lower_generator (i : ι) : I i ≤ valuationIdeal ν j regular (n i) := by
    apply sup_le
    · refine Ideal.span_le.mpr ?_
      intro x member
      obtain rfl := Set.mem_singleton_iff.mp member
      change (n i : WithTop ℤ) ≤ ν (j (z i))
      rw [valuesZ i]
      exact_mod_cast (min_le_left (a i) (b i))
    · refine Ideal.span_le.mpr ?_
      intro x member
      obtain rfl := Set.mem_singleton_iff.mp member
      change (n i : WithTop ℤ) ≤ ν (j (t i))
      rw [valuesT i]
      exact_mod_cast (min_le_right (a i) (b i))
  have lower : ((∑ i, n i : ℤ) : WithTop ℤ) ≤ ν (j f) := by
    have bound := valuation_ideal_product_bound ν j regular Finset.univ I n
      (fun i _ => lower_generator i)
    apply bound
    rw [show (∏ i, I i) = Ideal.span {f} from principal]
    exact Ideal.subset_span rfl
  have minimum_generator (i : ι) :
      ∃ c : R, c ∈ I i ∧ ν (j c) = (n i : WithTop ℤ) := by
    rcases le_total (a i) (b i) with first | second
    · exact ⟨z i, Submodule.mem_sup_left (Ideal.subset_span rfl),
        by simpa [n, min_eq_left first] using valuesZ i⟩
    · exact ⟨t i, Submodule.mem_sup_right (Ideal.subset_span rfl),
        by simpa [n, min_eq_right second] using valuesT i⟩
  choose c membership values using minimum_generator
  have product_member : (∏ i, c i) ∈ Ideal.span {f} := by
    rw [← principal]
    exact Ideal.prod_mem_prod (fun i _ => membership i)
  obtain ⟨d, factorization⟩ := Ideal.mem_span_singleton.mp product_member
  have product_value := valuation_product_value ν j Finset.univ c n (fun i _ => values i)
  have upper : ν (j f) ≤ ((∑ i, n i : ℤ) : WithTop ℤ) := by
    calc
      ν (j f) = ν (j f) + 0 := (add_zero _).symm
      _ ≤ ν (j f) + ν (j d) := add_le_add le_rfl (regular d)
      _ = ν (j (f * d)) := by rw [map_mul, ν.map_mul]
      _ = ((∑ i, n i : ℤ) : WithTop ℤ) := by
        rw [← factorization]
        exact product_value
  exact le_antisymm upper lower

#print axioms valuation_ideal_product_bound
#print axioms principal_pair_product_value

end
end BealCM.FiveFibre.ProjectiveCorrespondence
