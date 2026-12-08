import BinaryLeastPrimeCertificates
import BinaryResidualTripleExclusions

namespace BinaryResidualFiniteBound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd)

/-- The binary component at an odd multiple of six supplies 65. -/
theorem sixty_five_dvd_of_three {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) (three : 3 ∣ m) : 65 ∣ n := by
  obtain ⟨u, hu⟩ := three
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (3*u) by rwa [← hu])).2
  have pos : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)
  have binaryComponent := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at binaryComponent
  have hf : n.factorization 2 = 6*u := by omega
  have lift := Odd.nat_add_dvd_pow_add_pow (2^6 : ℕ) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact odd_dvd (by decide : Nat.Coprime 65 2)
    (((by decide : 65 ∣ 2^6+1).trans lift).trans binaryComponent)

/-- In particular the 13-divisibility used by the finite path table is automatic. -/
theorem thirteen_dvd_of_three {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) (three : 3 ∣ m) : 13 ∣ n :=
  (by decide : 13 ∣ 65).trans (sixty_five_dvd_of_three h binary om three)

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

/-- When 53 is the only repeated odd prime, every prime divisor of the odd
half-exponent that is 1 modulo 8 exceeds 4096 if 3 divides the half-exponent. -/
theorem prime_gt_4096_of_three {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p :=
  prime_gt_4096 h uniq
    (thirteen_dvd_of_three h ((Nat.factorization_def n Nat.prime_two).trans binary) om three)
    binary om three hp hd res

end BinaryResidualFiniteBound
