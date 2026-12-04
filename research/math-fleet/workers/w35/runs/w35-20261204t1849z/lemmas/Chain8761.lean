import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem prime_1723027 : Nat.Prime 1723027 := by
  refine lucas_primality 1723027 (3 : ZMod 1723027) ?_ (fun q hq hd => ?_)
  · rw [show 1723027 - 1 = 1723026 from by norm_num]
    reduce_mod_char
  · have e : 1723027 - 1 = [2 ^ 1, 3 ^ 1, 211 ^ 1, 1361 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1723027 - 1) / 2 = 861513 from by norm_num]
      have h2 : (3 : ZMod 1723027) ^ 861513 = ((1723026 : ℕ) : ZMod 1723027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1723027 - 1) / 3 = 574342 from by norm_num]
      have h2 : (3 : ZMod 1723027) ^ 574342 = ((1655569 : ℕ) : ZMod 1723027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1723027 - 1) / 211 = 8166 from by norm_num]
      have h2 : (3 : ZMod 1723027) ^ 8166 = ((83444 : ℕ) : ZMod 1723027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1723027 - 1) / 1361 = 1266 from by norm_num]
      have h2 : (3 : ZMod 1723027) ^ 1266 = ((999856 : ℕ) : ZMod 1723027) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_724581098257 : Nat.Prime 724581098257 := by
  refine lucas_primality 724581098257 (5 : ZMod 724581098257) ?_ (fun q hq hd => ?_)
  · rw [show 724581098257 - 1 = 724581098256 from by norm_num]
    reduce_mod_char
  · have e : 724581098257 - 1 = [2 ^ 4, 3 ^ 1, 8761 ^ 1, 1723027 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (724581098257 - 1) / 2 = 362290549128 from by norm_num]
      have h2 : (5 : ZMod 724581098257) ^ 362290549128 = ((724581098256 : ℕ) : ZMod 724581098257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (724581098257 - 1) / 3 = 241527032752 from by norm_num]
      have h2 : (5 : ZMod 724581098257) ^ 241527032752 = ((131499089574 : ℕ) : ZMod 724581098257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (724581098257 - 1) / 8761 = 82705296 from by norm_num]
      have h2 : (5 : ZMod 724581098257) ^ 82705296 = ((65372650848 : ℕ) : ZMod 724581098257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1723027).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (724581098257 - 1) / 1723027 = 420528 from by norm_num]
      have h2 : (5 : ZMod 724581098257) ^ 420528 = ((708411359244 : ℕ) : ZMod 724581098257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_243638567 : Nat.Prime 243638567 := by
  refine lucas_primality 243638567 (5 : ZMod 243638567) ?_ (fun q hq hd => ?_)
  · rw [show 243638567 - 1 = 243638566 from by norm_num]
    reduce_mod_char
  · have e : 243638567 - 1 = [2 ^ 1, 157 ^ 1, 775919 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243638567 - 1) / 2 = 121819283 from by norm_num]
      have h2 : (5 : ZMod 243638567) ^ 121819283 = ((243638566 : ℕ) : ZMod 243638567) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243638567 - 1) / 157 = 1551838 from by norm_num]
      have h2 : (5 : ZMod 243638567) ^ 1551838 = ((67776368 : ℕ) : ZMod 243638567) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243638567 - 1) / 775919 = 314 from by norm_num]
      have h2 : (5 : ZMod 243638567) ^ 314 = ((150245597 : ℕ) : ZMod 243638567) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w35_k_q8761 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 8761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP (hK5 4) E
  have h724581098257 : 724581098257 ∈ P :=
    S2 _ prime_724581098257 (by norm_num) (hnz (by norm_num))
      ((Nat.dvd_of_mod_eq_zero (by decide +kernel :
        (2 ^ 17522 + 1) % 724581098257 = 0)).trans hd)
  have h243638567 : 243638567 ∈ P := S1 243638567 prime_243638567 (by norm_num) (hnz (by norm_num))
    724581098257 h724581098257 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num))
    243638567 h243638567 (by norm_num)

theorem not_dvd_8761 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 8761 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 8761) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q8761 hP E hp

end OMA.W35
