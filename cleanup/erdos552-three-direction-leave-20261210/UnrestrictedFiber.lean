import Mathlib

/-! Exact index involutions for the unrestricted partial-fiber bases. -/
namespace Erdos552.UnrestrictedFiber

def halfMate (n i : ℕ) : ℕ := if i ≤ n then i+n else i-n

theorem halfMate_spec (n i : ℕ) (hi : 1 ≤ i) (hhi : i ≤ 2*n) :
    1 ≤ halfMate n i ∧ halfMate n i ≤ 2*n ∧
    halfMate n (halfMate n i) = i ∧
    (halfMate n i = i+n ∨ i = halfMate n i+n) := by
  by_cases h : i ≤ n
  · have hj : ¬ i+n ≤ n := by omega
    simp [halfMate, h, hj] <;> omega
  · have hj : i-n ≤ n := by omega
    simp [halfMate, h, hj] <;> omega

def adjacentMate (i : ℕ) : ℕ := if i%2=0 then i+1 else i-1

theorem adjacentMate_spec (b i : ℕ) (hi : i < 2*b) :
    adjacentMate i < 2*b ∧ adjacentMate (adjacentMate i) = i ∧
    (adjacentMate i = i+1 ∨ i = adjacentMate i+1) := by
  by_cases h : i%2=0
  · have hj : (i+1)%2 ≠ 0 := by omega
    simp [adjacentMate, h, hj] <;> omega
  · have hj : (i-1)%2 = 0 := by omega
    simp [adjacentMate, h, hj] <;> omega

theorem long_edge (t n i : ℕ) (ht : t < n) (hi : 1 ≤ i) (hhi : i ≤ n) :
    i < i+n ∧ i+n < 2*n+1 ∧
    t < (i+n)-i ∧ t < (2*n+1)-((i+n)-i) := by omega

theorem union_overlap (A B h : ℕ) (hA : 2*A ≤ B) (hh : 1 ≤ h) :
    (h+1)*A ≤ h*B := by
  have h0 : 0 ≤ (h-1 : ℤ) := by omega
  have h1 : 0 ≤ (A : ℤ) := by positivity
  have h2 : (2 : ℤ)*A ≤ B := by exact_mod_cast hA
  have hh0 : 0 ≤ (h : ℤ) := by positivity
  have h3 := mul_nonneg h0 h1
  have h4 := mul_nonneg hh0 (sub_nonneg.mpr h2)
  have goal : ((h : ℤ)+1)*A ≤ (h : ℤ)*B := by nlinarith
  exact_mod_cast goal

end Erdos552.UnrestrictedFiber

#print axioms Erdos552.UnrestrictedFiber.halfMate_spec
#print axioms Erdos552.UnrestrictedFiber.adjacentMate_spec
#print axioms Erdos552.UnrestrictedFiber.long_edge
#print axioms Erdos552.UnrestrictedFiber.union_overlap
