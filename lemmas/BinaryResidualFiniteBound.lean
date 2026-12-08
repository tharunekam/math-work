import BinaryLeastPrimeCertificates
import BinaryResidualTripleExclusions

namespace BinaryResidualFiniteBound

/-- When 3 divides the odd half of the binary exponent, all 133 primes up to
4096 which are 1 modulo 8 are impossible as its divisors on the 53/13 branch. -/
theorem prime_gt_4096 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p := by
  by_contra! le
  obtain ⟨left, right⟩ := BinaryResidualTripleExclusions.exclusions h
    (fun _ hq h2 hs => (uniq _).mp ⟨hq, h2, hs⟩)
    ((Nat.factorization_def n Nat.prime_two).trans binary) om
  rcases BinaryLeastPrime53.finite_alternatives h uniq hn13 binary om hp hd le res with rfl | rfl
  · exact left ((by decide : Nat.Coprime 3 2657).mul_dvd_of_dvd_of_dvd three hd)
  · exact right ((by decide : Nat.Coprime 3 3761).mul_dvd_of_dvd_of_dvd three hd)

end BinaryResidualFiniteBound
