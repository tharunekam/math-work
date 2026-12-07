prelude
import CoverBlock
import Init.Classical

namespace W388PrimeProgressions

def PrimeByDivisors (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p

private theorem prime_factor (n : Nat) (lo : 2 ≤ n) :
    ∃ p, p ≤ n ∧ PrimeByDivisors p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Classical.em (∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n) with
    | inl split =>
      obtain ⟨d,hd,lt,factor⟩ := split
      obtain ⟨p,le,prime,pd⟩ := ih d lt hd
      exact ⟨p,Nat.le_trans le (Nat.le_of_lt lt),prime,Nat.dvd_trans pd factor⟩
    | inr no =>
      exact ⟨n,Nat.le_refl n,⟨lo,fun d hd lt factor => no ⟨d,hd,lt,factor⟩⟩,Nat.dvd_refl n⟩

private theorem residue_of_dvd {p a n : Nat} (pos : 0 < p) (dv : p ∣ a+n) :
    n%p = (p-a%p)%p := by
  have ha := Nat.mod_lt a pos
  have hn := Nat.mod_lt n pos
  have h0 : (a%p+n%p)%p=0 := by rw [← Nat.add_mod, Nat.mod_eq_zero_of_dvd dv]
  cases Classical.em (a%p=0) with
  | inl zero =>
    simpa [zero] using h0
  | inr nonzero =>
    have div : p ∣ n+a%p := by
      apply Nat.dvd_of_mod_eq_zero
      simpa [Nat.add_mod,Nat.add_comm] using h0
    have hit := (Nat.mod_eq_sub_iff (show 0<a%p by omega) (Nat.le_of_lt ha)).2 div
    rwa [Nat.mod_eq_of_lt (show p-a%p<p by omega)]

/-- Transport a concrete small-divisor run to one simultaneous system of prime classes. -/
theorem cover_of_small_divisors {a x H : Nat}
    (w : ∀ n, 1 ≤ n → n ≤ H → W388CoverCertificate.HasSmallDivisor a x n) :
    ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ H →
      ∃ p, p ≤ x ∧ PrimeByDivisors p ∧ n%p = b p%p := by
  refine ⟨fun p => p-a%p, ?_⟩
  intro n lo hi
  obtain ⟨d,two,dx,dvd⟩ := w n lo hi
  obtain ⟨p,pd,prime,factor⟩ := prime_factor d two
  exact ⟨p,Nat.le_trans pd dx,prime,residue_of_dvd (by have := prime.1; omega) (Nat.dvd_trans factor dvd)⟩

end W388PrimeProgressions
#print axioms W388PrimeProgressions.cover_of_small_divisors
