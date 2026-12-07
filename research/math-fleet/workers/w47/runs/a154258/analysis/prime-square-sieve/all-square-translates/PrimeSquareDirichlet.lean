import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Fib.Basic
import PrimeSquareIndexEscape

namespace SunA154258.PrimeSquareGap

private theorem arithmetic_progressions (q a L : ℕ) (hq : q≠0) (co : a.Coprime q) :
    ∃ p, L<p ∧ Prime p ∧ p%q=a%q := by
  obtain ⟨p,large,hp,r⟩ := Nat.forall_exists_prime_gt_and_modEq L hq co
  exact ⟨p,large,Nat.prime_def.mp hp,r⟩

theorem arbitrarily_large_prime_square_gaps (B L : ℕ) :
    ∃ m, L<m ∧ m.Prime ∧ ∀ n, m^2-B≤n → n≤m^2+B → ¬n.Prime := by
  obtain ⟨m,large,hm,gap⟩ := unbounded arithmetic_progressions B L
  refine ⟨m,large,Nat.prime_def.mpr hm,?_⟩
  intro n low high hp
  rw [pow_two] at low high
  exact gap n low high (Nat.prime_def.mp hp)

theorem arbitrarily_large_prime_square_index_escape (S T H L : ℕ) :
    ∃ m, L<m ∧ m.Prime ∧ ∀ h≤H, ∀ p s t : ℕ, p.Prime →
      p+Nat.fib s+(Nat.fib t)^2=m^2+h → S<s ∨ T<t := by
  obtain ⟨m,large,hm,escape⟩ := simultaneous_index_escape arithmetic_progressions S T H L
  refine ⟨m,large,Nat.prime_def.mpr hm,?_⟩
  intro h hh p s t hp sum
  apply escape h hh p s t (Nat.prime_def.mp hp)
  have fib (k : ℕ) : Nat.fib k = SunA154258.FiniteUpper.value k :=
    SunA154258.FiniteUpper.agrees Nat.fib (by rfl) (by rfl)
       (fun k => by rw [Nat.fib_add_two] <;> omega) k
  simpa only [fib, pow_two] using sum

#print axioms arbitrarily_large_prime_square_gaps
#print axioms arbitrarily_large_prime_square_index_escape
end SunA154258.PrimeSquareGap
