import Mathlib

/-! Arithmetic consequences of the finite-field regular C4-free interval constructions.
The predicate of attainability is abstract: no graph existence theorem is assumed here. -/
namespace Erdos552.PrimeIntervalTail

theorem join_intervals {P : ℕ → Prop} {a b c d : ℕ}
    (hab : ∀ n, a ≤ n → n ≤ b → P n)
    (hcd : ∀ n, c ≤ n → n ≤ d → P n)
    (htouch : c ≤ b + 1) :
    ∀ n, a ≤ n → n ≤ d → P n := by
  intro n hn hd
  by_cases hnb : n ≤ b
  · exact hab n hn hnb
  · exact hcd n (by omega) hd

theorem prime_gap_bridge (a p q g : ℕ)
    (hp : a + g ≤ p) (hq : q ≤ p + g) :
    a * q ≤ p * p := by
  have hap : a ≤ p := by omega
  have h1 := Nat.mul_le_mul_left a hq
  have h2 := Nat.mul_le_mul_right g hap
  have h3 := Nat.mul_le_mul_left p hp
  nlinarith

theorem candidate_window {k c q N : ℕ}
    (hk : (c + 3)^2 < k)
    (hlo : (k + c + 1)^2 ≤ N)
    (hhi : N < (k + c + 3)^2)
    (hqlo : k*q ≤ N) (hqhi : N ≤ q*q) :
    k+c+1 ≤ q ∧ q ≤ k+2*c+6 := by
  constructor
  · by_contra! h
    have hsmall : q+1 ≤ k+c+1 := by omega
    have hmul := Nat.mul_le_mul hsmall hsmall
    nlinarith
  · by_contra! h
    have hlarge : k+2*c+7 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left k hlarge
    nlinarith

theorem two_components_impossible {k c N x y : ℕ}
    (hk : 2*(c+3) ≤ k) (hk' : (c+3)^2 ≤ k)
    (hN : N < (k+c+3)^2)
    (hx : k*(k+2) ≤ x) (hy : k*(k+2) ≤ y) :
    x+y ≠ N := by
  intro he
  have hmul := Nat.mul_le_mul_left k hk
  nlinarith

theorem no_field_in_band {P : ℕ → Prop} {k c N : ℕ}
    (hk : (c+3)^2 < k)
    (hlo : (k+c+1)^2 ≤ N) (hhi : N < (k+c+3)^2)
    (havoid : ∀ q, k+c+1 ≤ q → q ≤ k+2*c+6 → ¬ P q) :
    ¬ ∃ q, P q ∧ k*q ≤ N ∧ N ≤ q*q := by
  rintro ⟨q, hP, hqlo, hqhi⟩
  obtain ⟨ha, hb⟩ := candidate_window hk hlo hhi hqlo hqhi
  exact havoid q ha hb hP

end Erdos552.PrimeIntervalTail

#print axioms Erdos552.PrimeIntervalTail.join_intervals
#print axioms Erdos552.PrimeIntervalTail.prime_gap_bridge
#print axioms Erdos552.PrimeIntervalTail.candidate_window
#print axioms Erdos552.PrimeIntervalTail.two_components_impossible
#print axioms Erdos552.PrimeIntervalTail.no_field_in_band
