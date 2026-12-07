import ArbitraryWheel
import Mathlib.Data.Nat.Prime.Defs

namespace W388GapPersistence

/-- The interior gap classification with the usual prime predicate on the fresh factor.
    The first old unit is itself prime and is independent of the choice of fresh factor. -/
theorem classify_prime_extensions {m : Nat} (hm : 3 ≤ m) :
    ∃ s, s.Prime ∧ s < m ∧ m.Coprime s ∧
      (∀ j, 2 ≤ j → j < s → ¬m.Coprime j) ∧
      ∀ q, q.Prime → 3 ≤ q → (¬q ∣ m) →
        ∃ R, R < q ∧ q ∣ R*m+1 ∧ 0 < R ∧ 0 < q-R ∧ q-R < q ∧ R ≠ q-R ∧
          ∀ t, 0 < t → t < q →
            (t = R → IsGap (m*q) (t*m-1) (t*m+s)) ∧
            (t = q-R → IsGap (m*q) (t*m-s) (t*m+1)) ∧
            (t ≠ R → t ≠ q-R → IsGap (m*q) (t*m-1) (t*m+1)) := by
  obtain ⟨s,s2,room,su,first,factor,classify⟩ := classify_arbitrary_wheel hm
  have prime : s.Prime := by
    refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨s2,?_⟩
    intro ex
    obtain ⟨a,b,ha,hb,hab⟩ := ex
    cases factor a b hab with
    | inl e =>
      rw [e,Nat.one_mul] at hab
      omega
    | inr e =>
      rw [e,Nat.mul_one] at hab
      omega
  exact ⟨s,prime,room,su,first,fun q pq q3 fresh =>
    classify q q3 ((pq.coprime_iff_not_dvd).mpr fresh).symm
      (fun x h => pq.coprime_iff_not_dvd.mpr h)⟩

#print axioms classify_prime_extensions

end W388GapPersistence
