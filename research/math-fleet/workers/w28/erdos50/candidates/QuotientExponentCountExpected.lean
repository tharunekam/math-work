import Mathlib

open scoped Classical

def W28Expected : Prop := by
  classical
  exact ∀ (G : Type) [CommGroup G] (H : Subgroup G) (a b r : G),
    a ∈ H → b ∈ H →
      (∀ T B c : ℕ, a ^ T * b ^ B * r ^ c = 1 →
        orderOf (QuotientGroup.mk' H r) ∣ c) ∧
      (∀ C : ℕ, 0 < orderOf (QuotientGroup.mk' H r) →
        ((Finset.Ioc 0 C).filter (fun c : ℕ =>
          ∃ T B : ℕ, a ^ T * b ^ B * r ^ c = 1)).card ≤
            C / orderOf (QuotientGroup.mk' H r))
