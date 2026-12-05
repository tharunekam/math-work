import Repeated53Levels
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

/-! Transfer twelve modular witnesses to the repeated-53 unitary balance. -/

namespace Repeated53Levels

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd single_dvd)

/-- Twelve forbidden dyadic levels for the actual exponent of the repeated prime 53. -/
theorem unitary_twelve_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (hres : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 53 →
      q % 3 = 1 ∧ q % 5 ≠ 4) :
    ∀ k ∈ ([19, 20, 21, 29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
      n.factorization 53 % (2 * 2^k) ≠ 2^k := by
  have hn := h.2.ne'
  have h53n : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((hS 53).mpr rfl).2.2
  have h53 := single_dvd h (mem_pf hn (by norm_num : Nat.Prime 53) h53n)
  apply twelve_levels (P := {p | p ∈ n.primeFactors ∧ p ≠ 2})
  · intro q hq hq2 hd
    exact ⟨mem_pf hn hq (odd_dvd ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      (hd.trans h53)), hq2⟩
  · intro q r hq hq53 hr hr2 hd
    have hform := single_dvd h hq.1
    rw [fac_one hn hS hq.1 hq.2 hq53, pow_one, Nat.add_comm 1] at hform
    exact ⟨mem_pf hn hr (odd_dvd ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
      (hd.trans hform)), hr2⟩
  · intro q hq
    exact hres q hq.1

end Repeated53Levels
