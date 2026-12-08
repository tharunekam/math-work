import BinaryDivisorResidues
import BinaryResidualCofactorGap
import BinaryResidualMultiplicities
import BinaryLeastPrimeCertificates

namespace BinaryResidualCofactorProfile

/-- All divisors of the residual cofactor are 1 or 3 mod 8. Below 4097
only primes greater than 127 which are 3 modulo 8 can divide it. -/
theorem cofactor_profile {n m p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : p = 2657 ∨ p = 3761) (hm : m = p*k) :
    (∀ d : ℕ, d ∣ k → d % 8 = 1 ∨ d % 8 = 3) ∧
    (∀ r : ℕ, r.Prime → r ∣ k → 127 < r ∧ (r % 8 = 3 ∨ 4096 < r)) ∧
    (padicValNat 2 n = 2*p ∨ 2*(p*131) ≤ padicValNat 2 n) := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have km : k ∣ m := by rw [hm]; exact dvd_mul_left k p
  have allowed : ∀ d : ℕ, d ∣ k → d % 8 = 1 ∨ d % 8 = 3 :=
    fun d hd => BinaryDivisorResidues.divisor_residue h only hb om (hd.trans km)
  refine ⟨allowed, ?_, BinaryResidualCofactorGap.residual_binary_gap h only binary om hp hm⟩
  intro r hr hd
  refine ⟨BinarySmallResidues.cofactor_prime_gt_127 h only hb om hp hm hr hd, ?_⟩
  rcases allowed r hd with one | three
  · right
    by_contra! le
    have candidates := BinaryLeastPrime53.finite_alternatives_unconditional h only binary om hr (hd.trans km) le one
    have product : p*r ∣ m := by rw [hm]; exact Nat.mul_dvd_mul_left p hd
    obtain ⟨square, mixed, square'⟩ := BinaryResidualMultiplicities.exclusions h only binary om
    rcases hp with rfl | rfl <;> rcases candidates with rfl | rfl
    · exact square (by simpa only [sq] using product)
    · exact mixed product
    · exact mixed (by simpa only [Nat.mul_comm 3761 2657] using product)
    · exact square' (by simpa only [sq] using product)
  · exact Or.inl three

end BinaryResidualCofactorProfile
