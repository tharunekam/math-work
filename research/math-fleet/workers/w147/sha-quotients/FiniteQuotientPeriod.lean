import BSDResearch.OrbitPeriod

namespace BSDResearch

/-- If the values of a cocycle factor through a finite quotient, the order of
its class divides the order of that quotient. The action on the whole
coefficient group need not factor. Sum d over all quotient elements. -/
theorem period_dvd_card_of_finite_quotient
    {G Q A : Type*} [Group G] [Group Q] [Finite Q] [AddCommGroup A]
    (π : G →* Q) (onto : Function.Surjective π)
    (action : G → A →+ A) (c : G → A)
    (law : ∀ g h, c (g * h) = c g + action g (c h))
    (d : Q → A) (factor : ∀ g, c g = d (π g)) :
    period action c ∣ Nat.card Q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let S : A := ∑ u : Q, d u
  apply (period_dvd_iff action c (Nat.card Q)).2
  refine ⟨-S, ?_⟩
  intro g
  let shift : Q ≃ Q :=
    { toFun := fun u => π g * u
      invFun := fun u => (π g)⁻¹ * u
      left_inv := fun u => inv_mul_cancel_left _ u
      right_inv := fun u => mul_inv_cancel_left _ u }
  have term (u : Q) : d (π g * u) = c g + action g (d u) := by
    obtain ⟨h, rfl⟩ := onto u
    rw [← map_mul, ← factor, law, factor h]
  have reindex : (∑ u : Q, d (π g * u)) = S :=
    shift.sum_comp d
  have hsum : (∑ u : Q, (c g + action g (d u))) = S := by
    simpa only [term] using reindex
  have h : Fintype.card Q • c g + action g S = S := by
    simpa [Finset.sum_add_distrib, S, map_sum] using hsum
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card Q • c g = S - action g S := eq_sub_of_add_eq h
    _ = action g (-S) - (-S) := by rw [map_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]

end BSDResearch

#print axioms BSDResearch.period_dvd_card_of_finite_quotient
