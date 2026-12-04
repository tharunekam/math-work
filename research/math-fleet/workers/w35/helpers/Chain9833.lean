import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Exact exclusion of 9833 from the two-adic exponent.

The prime s = 2715677941 divides 2^19666 + 1. Its successor contains
u = 3107183. Both s+1 and u+1 contain 19, contradicting uniqueness
of odd non5 successor divisors in the squarefree-away5 balance.
-/

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_prime_2715677941 : Nat.Prime 2715677941 := by
  refine lucas_primality 2715677941 (6 : ZMod 2715677941) ?_ (fun q hq hd => ?_)
  · rw [show 2715677941 - 1 = 2715677940 from by norm_num]
    reduce_mod_char
  · have e : 2715677941 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 4603 ^ 1, 9833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2715677941 - 1) / 2 = 1357838970 from by norm_num]
      have h2 : (6 : ZMod 2715677941) ^ 1357838970 = ((2715677940 : ℕ) : ZMod 2715677941) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2715677941 - 1) / 3 = 905225980 from by norm_num]
      have h2 : (6 : ZMod 2715677941) ^ 905225980 = ((118029548 : ℕ) : ZMod 2715677941) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2715677941 - 1) / 5 = 543135588 from by norm_num]
      have h2 : (6 : ZMod 2715677941) ^ 543135588 = ((1424088171 : ℕ) : ZMod 2715677941) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2715677941 - 1) / 4603 = 589980 from by norm_num]
      have h2 : (6 : ZMod 2715677941) ^ 589980 = ((1473653674 : ℕ) : ZMod 2715677941) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2715677941 - 1) / 9833 = 276180 from by norm_num]
      have h2 : (6 : ZMod 2715677941) ^ 276180 = ((435083237 : ℕ) : ZMod 2715677941) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_k_q9833 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hs : 2715677941 ∈ P :=
    S2 _ w35_prime_2715677941 (by norm_num) (hnz (by norm_num))
      ((Nat.dvd_of_mod_eq_zero (by decide +kernel :
        (2 ^ 19666 + 1) % 2715677941 = 0)).trans hd)
  have hu : 3107183 ∈ P := S1 3107183 (by norm_num) (by norm_num) (hnz (by norm_num))
    _ hs (by norm_num)
  have heq : 2715677941 = 3107183 :=
    S3 19 (by norm_num) (by norm_num) (hnz (by norm_num))
      2715677941 hs 3107183 hu (by norm_num) (by norm_num)
  norm_num at heq

end OMA.W35
