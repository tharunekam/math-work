import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-! Convert Mathlib's real short-interval prime theorem into the integer input used by the construction. -/
namespace Ramsey552.RelativePrimes

theorem intervals (d : Nat) (positive : 0<d) :
    ∃ B : Nat, ∀ s : Nat, B≤s → ∃ p : Nat, p.Prime ∧ s<p ∧ d*p≤(d+1)*s := by
  have realpos : 0<(d:ℝ) := by exact_mod_cast positive
  have close := Nat.eventually_exists_prime_mem_Ioc (ε:=1/(d:ℝ)) (by positivity)
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp close
  obtain ⟨B,hB⟩ := exists_nat_ge A
  refine ⟨B,?_⟩
  intro s large
  have threshold : A≤(s:ℝ) := le_trans hB (by exact_mod_cast large)
  obtain ⟨p,prime,left,right⟩ := hA (s:ℝ) threshold
  refine ⟨p,prime,by exact_mod_cast left,?_⟩
  have bound : (d:ℝ)*(p:ℝ)≤((d:ℝ)+1)*s := calc
    _ ≤ (d:ℝ)*((1+1/(d:ℝ))*(s:ℝ)) := mul_le_mul_of_nonneg_left right realpos.le
    _ = _ := by field_simp [ne_of_gt realpos] <;> ring
  exact_mod_cast bound

#print axioms intervals
end Ramsey552.RelativePrimes
