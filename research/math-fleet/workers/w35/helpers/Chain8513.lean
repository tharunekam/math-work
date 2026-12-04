import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem prime_5634005557 : Nat.Prime 5634005557 := by
  refine lucas_primality 5634005557 (5 : ZMod 5634005557) ?_ (fun q hq hd => ?_)
  · rw [show 5634005557 - 1 = 5634005556 from by norm_num]
    reduce_mod_char
  · have e : 5634005557 - 1 = [2 ^ 2, 3 ^ 1, 131 ^ 1, 421 ^ 1, 8513 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5634005557 - 1) / 2 = 2817002778 from by norm_num]
      have h2 : (5 : ZMod 5634005557) ^ 2817002778 = ((5634005556 : ℕ) : ZMod 5634005557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5634005557 - 1) / 3 = 1878001852 from by norm_num]
      have h2 : (5 : ZMod 5634005557) ^ 1878001852 = ((5059275595 : ℕ) : ZMod 5634005557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5634005557 - 1) / 131 = 43007676 from by norm_num]
      have h2 : (5 : ZMod 5634005557) ^ 43007676 = ((166088161 : ℕ) : ZMod 5634005557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5634005557 - 1) / 421 = 13382436 from by norm_num]
      have h2 : (5 : ZMod 5634005557) ^ 13382436 = ((3981070274 : ℕ) : ZMod 5634005557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5634005557 - 1) / 8513 = 661812 from by norm_num]
      have h2 : (5 : ZMod 5634005557) ^ 661812 = ((3501704455 : ℕ) : ZMod 5634005557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2817002779 : Nat.Prime 2817002779 := by
  refine lucas_primality 2817002779 (2 : ZMod 2817002779) ?_ (fun q hq hd => ?_)
  · rw [show 2817002779 - 1 = 2817002778 from by norm_num]
    reduce_mod_char
  · have e : 2817002779 - 1 = [2 ^ 1, 3 ^ 1, 131 ^ 1, 421 ^ 1, 8513 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2817002779 - 1) / 2 = 1408501389 from by norm_num]
      have h2 : (2 : ZMod 2817002779) ^ 1408501389 = ((2817002778 : ℕ) : ZMod 2817002779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2817002779 - 1) / 3 = 939000926 from by norm_num]
      have h2 : (2 : ZMod 2817002779) ^ 939000926 = ((1220777525 : ℕ) : ZMod 2817002779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2817002779 - 1) / 131 = 21503838 from by norm_num]
      have h2 : (2 : ZMod 2817002779) ^ 21503838 = ((1787503321 : ℕ) : ZMod 2817002779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2817002779 - 1) / 421 = 6691218 from by norm_num]
      have h2 : (2 : ZMod 2817002779) ^ 6691218 = ((39733369 : ℕ) : ZMod 2817002779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2817002779 - 1) / 8513 = 330906 from by norm_num]
      have h2 : (2 : ZMod 2817002779) ^ 330906 = ((2813954444 : ℕ) : ZMod 2817002779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w35_k_q8513 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8513) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP (hK5 4) E
  have h5634005557 : 5634005557 ∈ P :=
    S2 _ prime_5634005557 (by norm_num) (hnz (by norm_num))
      ((Nat.dvd_of_mod_eq_zero (by decide +kernel :
        (2 ^ 17026 + 1) % 5634005557 = 0)).trans hd)
  have h2817002779 : 2817002779 ∈ P := S1 2817002779 prime_2817002779 (by norm_num) (hnz (by norm_num))
    5634005557 h5634005557 (by norm_num)
  have h21013 : 21013 ∈ P := S1 21013 (by norm_num) (by norm_num) (hnz (by norm_num))
    2817002779 h2817002779 (by norm_num)
  have h6703 : 6703 ∈ P := S1 6703 (by norm_num) (by norm_num) (hnz (by norm_num))
    2817002779 h2817002779 (by norm_num)
  have h419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num))
    6703 h6703 (by norm_num)
  have heq : 21013 = 419 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
    21013 h21013 419 h419 (by norm_num) (by norm_num)
  norm_num at heq

theorem not_dvd_8513 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 8513 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 8513) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q8513 hP E hp

end OMA.W35
