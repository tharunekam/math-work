import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum

namespace Repeated41FullBinaryCofactorD20

/-- The complete binary component has exactly one factor of 5 at every odd index
coprime to 5, with no primality assumption on the index. -/
theorem single_five {u : ℕ} (odd : u % 2 = 1) (away : ¬5 ∣ u) :
    5 ∣ 4 ^ u + 1 ∧ ¬25 ∣ 4 ^ u + 1 := by
  have classes : u % 10 = 1 ∨ u % 10 = 3 ∨ u % 10 = 7 ∨ u % 10 = 9 := by omega
  have periodic : 4 ^ (10 * (u / 10)) % 25 = 1 := by
    rw [pow_mul, Nat.pow_mod, show 4 ^ 10 % 25 = 1 by decide, one_pow]
    decide
  have split : u = 10*(u/10) + u%10 := by omega
  have rem : (4^u + 1) % 25 = (4^(u%10) % 25 + 1) % 25 := by
    calc
      _ = (4^(10*(u/10)) * 4^(u%10) + 1) % 25 := by rw [← pow_add, ← split]
      _ = _ := by rw [Nat.add_mod, Nat.mul_mod, periodic, one_mul, Nat.mod_mod, show 1 % 25 = 1 by decide]
  rcases classes with h | h | h | h <;> rw [h] at rem <;> norm_num at rem <;> omega

/-- The factorial of a cutoff is coprime to the binary cofactor whenever all prime roots
other than 5 exceed that cutoff. The statement does not evaluate the factorial. -/
theorem coprime_factorial {u bound : ℕ} (odd : u % 2 = 1) (away : ¬5 ∣ u)
    (gap : ∀ p : ℕ, p.Prime → p ∣ 4^u+1 → p = 5 ∨ bound < p) :
    Nat.Coprime ((4^u+1)/5) bound.factorial := by
  obtain ⟨five, no25⟩ := single_five odd away
  have product := Nat.mul_div_cancel' five
  by_contra common
  obtain ⟨p, prime, cofactor, small⟩ := Nat.Prime.not_coprime_iff_dvd.mp common
  have bigfactor : p ∣ 4^u+1 := product ▸ dvd_mul_of_dvd_right cofactor 5
  rcases gap p prime bigfactor with rfl | above
  · obtain ⟨k, hk⟩ := cofactor
    exact no25 ⟨k, by omega⟩
  · exact (Nat.not_lt_of_ge (prime.dvd_factorial.mp small)) above

#print axioms single_five
#print axioms coprime_factorial
end Repeated41FullBinaryCofactorD20
