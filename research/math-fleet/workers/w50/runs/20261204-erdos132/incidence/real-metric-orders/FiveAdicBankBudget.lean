import Mathlib

namespace Erdos132.FiveAdicBankBudget

open Finset
open scoped BigOperators

/-- Inclusion-exclusion for the directed weighted edge count of a regular graph. -/
theorem complement_edges {α : Type*} [Fintype α]
    (edge : α → α → ℤ) (u : α → ℤ) (d : ℤ)
    (outgoing : ∀ x, ∑ y, edge x y = d) (incoming : ∀ y, ∑ x, edge x y = d) :
    (∑ x, ∑ y, (1-u x)*(1-u y)*edge x y) =
      (∑ x, ∑ y, edge x y) - 2*d*(∑ x, u x) +
      (∑ x, ∑ y, u x*u y*edge x y) := by
  have left : (∑ x, ∑ y, u x * edge x y) = (∑ x, u x)*d := by
    calc
      _ = ∑ x, u x * (∑ y, edge x y) := by simp_rw [Finset.mul_sum]
      _ = (∑ x, u x)*d := by simp_rw [outgoing, Finset.sum_mul]
  have right : (∑ x, ∑ y, u y * edge x y) = (∑ y, u y)*d := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ y, u y * (∑ x, edge x y) := by simp_rw [Finset.mul_sum]
      _ = (∑ y, u y)*d := by simp_rw [incoming, Finset.sum_mul]
  have expand (x y : α) :
      (1-u x)*(1-u y)*edge x y =
        edge x y - u x*edge x y - u y*edge x y + u x*u y*edge x y := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [left, right]
  ring

/-- The one old diameter left by the saturated even frequency budget adds at
most a single digit-valence to each norm bank. -/
theorem one_double (missing internal duplicated occurrences : ℤ)
    (edges : occurrences = 75 - 6*missing + internal + duplicated)
    (inside : 2*internal ≤ missing*(missing-1)) (degree : duplicated ≤ 6) :
    2*occurrences ≤ 162-12*missing+missing*(missing-1) := by
  omega

theorem twenty_two (internal duplicated occurrences : ℤ)
    (edges : occurrences = 75-6*4+internal+duplicated)
    (inside : 2*internal ≤ 4*(4-1)) (degree : duplicated ≤ 6)
    (three_abundant : 3*23 ≤ occurrences) : False := by
  have cap := one_double 4 internal duplicated occurrences edges inside degree
  omega

theorem twenty_four (internal duplicated occurrences : ℤ)
    (edges : occurrences = 75-6*2+internal+duplicated)
    (inside : 2*internal ≤ 2*(2-1)) (degree : duplicated ≤ 6)
    (three_abundant : 3*25 ≤ occurrences) : False := by
  have cap := one_double 2 internal duplicated occurrences edges inside degree
  omega

#print axioms complement_edges
#print axioms one_double
#print axioms twenty_two
#print axioms twenty_four
end Erdos132.FiveAdicBankBudget
