import Mathlib

/-! Uncompiled delegated support draft. The arithmetic transfer is separated
from inert-prime stripping and from the canonical root. -/
namespace W13InertQuartic

theorem sophieGermain (x b : ℤ) :
    x^4 + 4*b^4 = (x^2-2*x*b+2*b^2)*(x^2+2*x*b+2*b^2) := by
  ring

theorem fourDivisors (U V : ℕ) (hU : 1 < U) (hUV : U < V) :
    4 ≤ (U*V).divisors.card := by
  classical
  let S : Finset ℕ := {1,U,V,U*V}
  have hprod : V < U*V := by nlinarith
  have hcard : S.card = 4 := by
    have h1U : 1 ≠ U := by omega
    have h1V : 1 ≠ V := by omega
    have h1P : 1 ≠ U*V := by omega
    have hUV' : U ≠ V := by omega
    have hUP : U ≠ U*V := by omega
    have hVP : V ≠ U*V := by omega
    simp [S, h1U, h1V, h1P, hUV', hUP, hVP]
  have h0 : U*V ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hsub : S ⊆ (U*V).divisors := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0⟩
    rcases hz with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨V,rfl⟩
    · exact ⟨U,Nat.mul_comm _ _⟩
    · exact dvd_refl _
  simpa only [hcard] using Finset.card_le_card hsub

/-- Weighted transfer after inert primes have been separated. The caller
supplies the coprimality and dyadic divisor-cardinality lemmas. -/
theorem weightedLower (k C U V m : ℕ)
    (hU : 1 < U) (hUV : U < V)
    (hC : C.Coprime (U*V)) (h2 : (2^k).Coprime (C*(U*V)))
    (hcard : (2^k : ℕ).divisors.card = k+1)
    (hd : 2^k*(C*(U*V)) ∣ m) (hm : m ≠ 0) :
    4*(k+1)*C.divisors.card ≤ m.divisors.card := by
  have hprod : (2^k*(C*(U*V))).divisors.card =
      (k+1)*C.divisors.card*(U*V).divisors.card := by
    rw [h2.card_divisors_mul, hC.card_divisors_mul, hcard, Nat.mul_assoc]
  have h := Nat.mul_le_mul_left ((k+1)*C.divisors.card) (fourDivisors U V hU hUV)
  calc
    4*(k+1)*C.divisors.card ≤ (2^k*(C*(U*V))).divisors.card := by
      rw [hprod]
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    _ ≤ m.divisors.card := Finset.card_le_card (Nat.divisors_subset_of_dvd hm hd)

theorem successorViolation (n j m lower : ℕ) (hj : 0 < j)
    (hm : m+j=n) (hl : lower ≤ m.divisors.card) (hb : j+2 < lower) :
    m<n ∧ n+2<m+m.divisors.card := by omega

theorem seed_arithmetic :
    (50*(4*858463960636318+1) : ℕ) = 171692792127263648+2 ∧
    (268*5031^4+20 : ℕ) = 171692792127263648 ∧ 20+2 < 24 := by norm_num

#print axioms sophieGermain
#print axioms fourDivisors
#print axioms weightedLower
#print axioms successorViolation
#print axioms seed_arithmetic
end W13InertQuartic
