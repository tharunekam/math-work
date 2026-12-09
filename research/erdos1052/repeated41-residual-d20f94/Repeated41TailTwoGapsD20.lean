import Repeated41TailExceptionalD20
import Repeated41TailInterval3000D20

/-! Consequences of the repeated-41 supplier hypotheses after combining the
checked interval with the newly certified prime factors. -/

namespace Repeated41TailTwoGapsD20
open Repeated41Tail1913Structure Repeated41TailExceptionalD20

/-- The only possible nontrivial divisors below 3001 are 2657 and 2659. -/
theorem divisor_cases {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) {d : Nat} (hd : d ∣ a / 2) (hd2 : 2 ≤ d) :
    d = 2657 ∨ d = 2659 ∨ 3001 ≤ d := by
  have prior := (Repeated41TailAfter1979D20.structural_bounds L ha h20 h28 h64 h3).1
  have classes := fun k hk => Repeated41Tail1913.classes_of_laws L ha h20 (d := k) hk
  rcases Repeated41TailInterval3000D20.lower_or_exception L prior classes d hd hd2 with big | ex
  · have hc := classes d hd
    omega
  · simp only [Repeated41TailInterval3000D20.exceptions, List.mem_cons, List.not_mem_nil, or_false] at ex
    rcases ex with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (exclude2129 L hd).elim
    · exact (exclude2267 L hd).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (exclude2897 L hd).elim
    · exact (exclude2971 L hd).elim

/-- Below 6002 the full exponent has only two remaining possibilities. -/
theorem exponent_cases {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) : a = 5314 ∨ a = 5318 ∨ 6002 ≤ a := by
  have := divisor_cases L ha h20 h28 h64 h3 (Nat.dvd_refl (a / 2)) (by omega)
  omega

/-- An odd half-exponent with two nontrivial factors is at least 2657 squared. -/
theorem prime_half_of_lt {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) (small : a < 14119298) :
    Repeated41TailRows.PrimeDivisors (a / 2) := by
  have low (x : Nat) (hx : x ∣ a / 2) (hx2 : 2 ≤ x) : 2657 ≤ x := by
    have := divisor_cases L ha h20 h28 h64 h3 hx hx2
    omega
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases one : d = 1
  · exact Or.inl one
  obtain ⟨q, hq⟩ := hd
  by_cases unit : q = 1
  · exact Or.inr (by simpa [unit] using hq.symm)
  have nonzero (x y : Nat) (eq : a / 2 = x * y) : x ≠ 0 := by
    intro h
    simp [h] at eq
    omega
  have dpos := nonzero d q hq
  have hq' : a / 2 = q * d := by simpa [Nat.mul_comm] using hq
  have qpos := nonzero q d hq'
  have bd := low d ⟨q, hq⟩ (by omega)
  have bq := low q ⟨d, hq'⟩ (by omega)
  have product := Nat.mul_le_mul bd bq
  change 7059649 ≤ d * q at product
  omega

end Repeated41TailTwoGapsD20
#print axioms Repeated41TailTwoGapsD20.divisor_cases
#print axioms Repeated41TailTwoGapsD20.exponent_cases
#print axioms Repeated41TailTwoGapsD20.prime_half_of_lt
