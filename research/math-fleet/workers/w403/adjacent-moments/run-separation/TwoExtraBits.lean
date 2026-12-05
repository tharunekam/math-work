import LeadingMoment

namespace AdjacentMoments.TwoExtraBits
open LeadingMoment

/-- The augmentation above the empty subset is divisible by d times the shared dyadic weight. -/
theorem first_order (d M : Nat) (xs : List Nat) (h : ∀ x ∈ xs, M ∣ x) :
    ∃ n, moment d xs = 1 + d*M*n := by
  induction xs with
  | nil => exact ⟨0,by simp [moment]⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := h x (by simp)
    obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨v+a*moment (d+1) xs,?_⟩
    rw [moment,hv]
    grind

/-- Distinct powers of two have at most one weight outside the doubled common divisor.
For odd d this gives two further binary digits beyond the plain quadratic estimate. -/
theorem quadratic_remainder (d M : Nat) (xs : List Nat)
    (he : ∃ b, d+1=2*b)
    (h : ∀ x ∈ xs, M ∣ x)
    (hp : xs.Pairwise (fun _ y => 2*M ∣ y)) :
    ∃ n, moment d xs = 1+d*xs.sum+(4*M*M)*n := by
  induction xs with
  | nil => exact ⟨0,by simp [moment]⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := h x (by simp)
    obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy])) (List.pairwise_cons.mp hp).2
    obtain ⟨w,hw⟩ := first_order (d+1) (2*M) xs (List.pairwise_cons.mp hp).1
    obtain ⟨b,hb⟩ := he
    refine ⟨v+d*a*b*w,?_⟩
    rw [moment,hv,hw,hb,List.sum_cons]
    grind

#print axioms quadratic_remainder
end AdjacentMoments.TwoExtraBits
