import Repeated53Levels
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

/-! The level-23 seed prime and its occurrence in a unitary perfect number. -/

namespace Unitary53Level23

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd)

theorem seed_prime : Nat.Prime 970157363036161 :=
  Repeated53Levels.prime_of_lucas 970157363036161 14 13
    [(2, 24), (3, 1), (5, 1), (13, 2), (22811, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/-- The seed divides every unitary perfect number at level 23. -/
theorem seed_dvd_of_level {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 % 16777216 = 8388608) : 970157363036161 ∣ n := by
  have hn := h.2.ne'
  have h53n : 53 ∣ n := ((by norm_num : Nat.Prime 53).dvd_iff_one_le_factorization hn).mpr (by omega)
  have h53 := single_dvd h (mem_pf hn (by norm_num : Nat.Prime 53) h53n)
  have seed := Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^23) 970157363036161 6
    (by norm_num) (by norm_num) (by decide +kernel)
  exact odd_dvd ((Nat.coprime_primes seed_prime Nat.prime_two).mpr (by decide))
      ((seed.trans (Repeated53Levels.pow53_dvd (k := 23) level)).trans h53)

end Unitary53Level23
