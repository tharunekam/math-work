import Mathlib

namespace Erdos132.TwoPhaseWitness

theorem cover_two_places {ι : Type*} (a b : ι → ℤ)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ j, b j ≠ 0) :
    (∃ i, a i ≠ 0 ∧ b i ≠ 0) ∨
      ∃ i j, a i + a j ≠ 0 ∧ b i + b j ≠ 0 := by
  classical
  by_cases h : ∃ i, a i ≠ 0 ∧ b i ≠ 0
  · exact Or.inl h
  · obtain ⟨i, ai⟩ := ha
    obtain ⟨j, bj⟩ := hb
    have bi : b i = 0 := by
      by_contra hbi
      exact h ⟨i, ai, hbi⟩
    have aj : a j = 0 := by
      by_contra haj
      exact h ⟨j, haj, bj⟩
    exact Or.inr ⟨i, j, by simpa [aj] using ai, by simpa [bi] using bj⟩

def trace {K : Type*} [Field K] (u : K) : K := u + u⁻¹

theorem product_trace {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    trace (u * v) + trace (u / v) = trace u * trace v ∧
      trace (u * v) * trace (u / v) = trace u ^ 2 + trace v ^ 2 - 4 := by
  constructor <;> unfold trace <;> field_simp [hu, hv] <;> ring

theorem quadratic_inverse_certificate {R : Type*} [CommRing R]
    (p x a b c h k : R) (root : p * a * x ^ 2 + p * b * x + c = 0)
    (bezout : h * c + k * p = 1) : p * (k - h * (a * x ^ 2 + b * x)) = 1 := by
  linear_combination bezout - h * root

#print axioms cover_two_places
#print axioms product_trace
#print axioms quadratic_inverse_certificate

end Erdos132.TwoPhaseWitness
