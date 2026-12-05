import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace A087597.MovingCRT

/-- The two coprime divisors lie on different factors of the consecutive product. -/
def MixedAllocation (p q n : ℤ) : Prop :=
  (p ∣ n ∧ q ∣ n + 1) ∨ (p ∣ n + 1 ∧ q ∣ n)

theorem primePower_consecutive {p n : ℤ} (hp : Prime p) (k : ℕ)
    (h : p ^ k ∣ n * (n + 1)) : p ^ k ∣ n ∨ p ^ k ∣ n + 1 := by
  by_cases hn : p ∣ n
  · left
    apply hp.pow_dvd_of_dvd_mul_right k _ h
    intro hn1
    apply hp.not_dvd_one
    simpa using dvd_sub hn1 hn
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k hn h)

theorem consecutive_classes {p q n : ℤ} (hp : Prime p) (hq : Prime q)
    (hc : IsCoprime p q) (a b : ℕ) :
    p ^ a * q ^ b ∣ n * (n + 1) ↔
      p ^ a * q ^ b ∣ n ∨ p ^ a * q ^ b ∣ n + 1 ∨ MixedAllocation (p ^ a) (q ^ b) n := by
  constructor
  · intro h
    have hp' := primePower_consecutive hp a ((dvd_mul_right _ _).trans h)
    have hq' := primePower_consecutive hq b ((dvd_mul_left _ _).trans h)
    have hc' : IsCoprime (p ^ a) (q ^ b) := hc.pow
    rcases hp' with hpn | hpn <;> rcases hq' with hqn | hqn
    · exact Or.inl (hc'.mul_dvd hpn hqn)
    · exact Or.inr (Or.inr (Or.inl ⟨hpn, hqn⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hpn, hqn⟩))
    · exact Or.inr (Or.inl (hc'.mul_dvd hpn hqn))
  · rintro (h | h | ⟨hp', hq'⟩ | ⟨hp', hq'⟩)
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
    · exact mul_dvd_mul hp' hq'
    · simpa only [mul_comm n (n + 1)] using mul_dvd_mul hp' hq'

private theorem centered_of_sides {p q n j : ℤ} (hc : IsCoprime p q)
    (h : (p ∣ j - n ∧ q ∣ j - n) ∨ (p ∣ j + n + 1 ∧ q ∣ j + n + 1)) :
    ∃ e c : ℤ, (e = 1 ∨ e = -1) ∧ 2*j+1 = e*(2*n+1) + 2*c*(p*q) := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨c, h⟩ := hc.mul_dvd hp hq
    exact ⟨1, c, Or.inl rfl, by linear_combination 2*h⟩
  · obtain ⟨c, h⟩ := hc.mul_dvd hp hq
    exact ⟨-1, c, Or.inr rfl, by linear_combination 2*h⟩

/-- Same allocation gives sign +1. Interchanging the two factors gives sign -1. -/
theorem centered_of_mixed {p q n j : ℤ} (hc : IsCoprime p q)
    (hn : MixedAllocation p q n) (hj : MixedAllocation p q j) :
    ∃ e c : ℤ, (e = 1 ∨ e = -1) ∧ 2*j+1 = e*(2*n+1) + 2*c*(p*q) := by
  apply centered_of_sides hc
  rcases hn with ⟨pn, qn⟩ | ⟨pn, qn⟩ <;> rcases hj with ⟨pj, qj⟩ | ⟨pj, qj⟩
  · exact Or.inl ⟨dvd_sub pj pn, by simpa using dvd_sub qj qn⟩
  · exact Or.inr ⟨by simpa only [add_assoc, add_comm, add_left_comm] using dvd_add pj pn,
                   by simpa only [add_assoc, add_comm, add_left_comm] using dvd_add qj qn⟩
  · exact Or.inr ⟨by simpa only [add_assoc, add_comm, add_left_comm] using dvd_add pj pn,
                   by simpa only [add_assoc, add_comm, add_left_comm] using dvd_add qj qn⟩
  · exact Or.inl ⟨by simpa using dvd_sub pj pn, dvd_sub qj qn⟩

private theorem coprime_two_five : IsCoprime (2 : ℤ) 5 :=
  ⟨-2, 1, by decide⟩

/-- Any two non-pure roots of the decimal consecutive-product modulus obey
the affine centered-index relation. Neither a bound on their sizes nor a positive
exponent assumption is needed. -/
theorem centered_of_decimal_roots (a b : ℕ) (n j : ℤ)
    (hn : (2:ℤ)^a * 5^b ∣ n*(n+1)) (hj : (2:ℤ)^a * 5^b ∣ j*(j+1))
    (hn0 : ¬ (2:ℤ)^a * 5^b ∣ n) (hn1 : ¬ (2:ℤ)^a * 5^b ∣ n+1)
    (hj0 : ¬ (2:ℤ)^a * 5^b ∣ j) (hj1 : ¬ (2:ℤ)^a * 5^b ∣ j+1) :
    ∃ e c : ℤ, (e = 1 ∨ e = -1) ∧ 2*j+1 = e*(2*n+1) + 2*c*((2:ℤ)^a * 5^b) := by
  have hp : Prime (5 : ℤ) := Int.prime_ofNat_iff.mpr (by decide)
  apply centered_of_mixed coprime_two_five.pow
  · exact (((consecutive_classes Int.prime_two hp coprime_two_five a b).mp hn).resolve_left hn0).resolve_left hn1
  · exact (((consecutive_classes Int.prime_two hp coprime_two_five a b).mp hj).resolve_left hj0).resolve_left hj1

end A087597.MovingCRT

#print axioms A087597.MovingCRT.primePower_consecutive
#print axioms A087597.MovingCRT.consecutive_classes
#print axioms A087597.MovingCRT.centered_of_mixed
#print axioms A087597.MovingCRT.centered_of_decimal_roots
