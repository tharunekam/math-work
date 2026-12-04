import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem prime_18790537 : Nat.Prime 18790537 := by
  refine lucas_primality 18790537 (5 : ZMod 18790537) ?_ (fun q hq hd => ?_)
  · rw [show 18790537 - 1 = 18790536 from by norm_num]
    reduce_mod_char
  · have e : 18790537 - 1 = [2 ^ 3, 3 ^ 1, 83 ^ 1, 9433 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18790537 - 1) / 2 = 9395268 from by norm_num]
      have h2 : (5 : ZMod 18790537) ^ 9395268 = ((18790536 : ℕ) : ZMod 18790537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18790537 - 1) / 3 = 6263512 from by norm_num]
      have h2 : (5 : ZMod 18790537) ^ 6263512 = ((15737827 : ℕ) : ZMod 18790537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18790537 - 1) / 83 = 226392 from by norm_num]
      have h2 : (5 : ZMod 18790537) ^ 226392 = ((8387543 : ℕ) : ZMod 18790537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18790537 - 1) / 9433 = 1992 from by norm_num]
      have h2 : (5 : ZMod 18790537) ^ 1992 = ((17306674 : ℕ) : ZMod 18790537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w35_k_q9433 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9433) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP (hK5 4) E
  have h18790537 : 18790537 ∈ P :=
    S2 _ prime_18790537 (by norm_num) (hnz (by norm_num))
      ((Nat.dvd_of_mod_eq_zero (by decide +kernel :
        (2 ^ 18866 + 1) % 18790537 = 0)).trans hd)
  have h722713 : 722713 ∈ P := S1 722713 (by norm_num) (by norm_num) (hnz (by norm_num))
    18790537 h18790537 (by norm_num)
  have h361357 : 361357 ∈ P := S1 361357 (by norm_num) (by norm_num) (hnz (by norm_num))
    722713 h722713 (by norm_num)
  have h180679 : 180679 ∈ P := S1 180679 (by norm_num) (by norm_num) (hnz (by norm_num))
    361357 h361357 (by norm_num)
  have h4517 : 4517 ∈ P := S1 4517 (by norm_num) (by norm_num) (hnz (by norm_num))
    180679 h180679 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num))
    4517 h4517 (by norm_num)

theorem not_dvd_9433 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 9433 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 9433) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q9433 hP E hp

end OMA.W35
