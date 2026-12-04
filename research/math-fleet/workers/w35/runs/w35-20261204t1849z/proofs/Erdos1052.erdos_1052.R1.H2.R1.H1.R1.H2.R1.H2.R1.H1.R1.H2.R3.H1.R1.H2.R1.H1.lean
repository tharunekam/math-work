import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

-- Work in progress: six candidate certificate cases; five research cases remain.
-- The complete exact target below is not ready for submission.

-- Candidate certificate for q = 7873.

/-! Exact exclusion of 7873 from the two-adic exponent.

The factor s = 26384897608780675717 of 2^15746 + 1 forces the
simple primes 13 and 307 into the unitary-perfect balance.  Both successor
values are divisible by 7, contradicting the uniqueness in `facts`.
The large prime is certified by Lucas's criterion with base 6.
-/

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem prime_26384897608780675717 : Nat.Prime 26384897608780675717 := by
  refine lucas_primality 26384897608780675717 (6 : ZMod 26384897608780675717) ?_ (fun q hq hd => ?_)
  · rw [show 26384897608780675717 - 1 = 26384897608780675716 from by norm_num]
    reduce_mod_char
  · have e : 26384897608780675717 - 1 = [2 ^ 2, 3 ^ 2, 7873 ^ 1, 5737 ^ 1, 19141 ^ 1, 847741 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 2 = 13192448804390337858 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 13192448804390337858 = ((26384897608780675716 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 3 = 8794965869593558572 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 8794965869593558572 = ((5034370904658007268 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 7873 = 3351314315861892 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 3351314315861892 = ((10421651646676771741 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 5737 = 4599075755408868 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 4599075755408868 = ((21719377761565178053 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 19141 = 1378449276881076 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 1378449276881076 = ((12240231654926159390 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26384897608780675717 - 1) / 847741 = 31123772011476 from by norm_num]
      have h2 : (6 : ZMod 26384897608780675717) ^ 31123772011476 = ((12079994624016725465 : ℕ) : ZMod 26384897608780675717) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem w35_k_q7873 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7873) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hs : 26384897608780675717 ∈ P :=
    S2 _ prime_26384897608780675717 (by norm_num) (hnz (by norm_num))
      ((Nat.dvd_of_mod_eq_zero (by decide +kernel :
        (2 ^ 15746 + 1) % 26384897608780675717 = 0)).trans hd)
  have h13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num))
    _ hs (by norm_num)
  have h307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num))
    _ hs (by norm_num)
  have heq : 13 = 307 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
    13 h13 307 h307 (by norm_num) (by norm_num)
  norm_num at heq

theorem not_dvd_7873 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 7873 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 7873) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q7873 hP E hp

end OMA.W35

-- Candidate certificate for q = 8513.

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

-- Candidate certificate for q = 8761.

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

-- Candidate certificate for q = 9433.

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

-- Candidate certificate for q = 9473.

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem prime9473_1482388249878475515955261 : Nat.Prime 1482388249878475515955261 := by
  refine lucas_primality 1482388249878475515955261 (6 : ZMod 1482388249878475515955261) ?_ (fun q hq hd => ?_)
  · rw [show 1482388249878475515955261 - 1 = 1482388249878475515955260 from by norm_num]
    reduce_mod_char
  · have e : 1482388249878475515955261 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 1, 7 ^ 1, 9473 ^ 1, 64579 ^ 1, 599657 ^ 1, 3207079 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 2 = 741194124939237757977630 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 741194124939237757977630 = ((1482388249878475515955260 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 3 = 494129416626158505318420 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 494129416626158505318420 = ((109343286673279249062916 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 5 = 296477649975695103191052 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 296477649975695103191052 = ((619875740299185297322817 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 7 = 211769749982639359422180 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 211769749982639359422180 = ((173186545834834789568038 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 9473 = 156485617003956034620 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 156485617003956034620 = ((464836981591965806098561 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 64579 = 22954648568086769940 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 22954648568086769940 = ((958907228120882874474902 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 599657 = 2472060277589481180 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 2472060277589481180 = ((388008510485121415529840 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1482388249878475515955261 - 1) / 3207079 = 462223802369219940 from by norm_num]
      have h2 : (6 : ZMod 1482388249878475515955261) ^ 462223802369219940 = ((1054740630679183341087830 : ℕ) : ZMod 1482388249878475515955261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- The forced initial prime has 13 squared in its successor. -/
theorem w35_k_q9473 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 9473) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨_, S2, _, _, _, S6, _, _⟩ := facts hP (hK5 4) E
  have hs : 1482388249878475515955261 ∈ P := S2 1482388249878475515955261 prime9473_1482388249878475515955261
    (by norm_num) (by norm_num)
    ((Nat.dvd_of_mod_eq_zero (by decide +kernel : (2 ^ (2 * 9473) + 1) % 1482388249878475515955261 = 0)).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (by norm_num) 1482388249878475515955261 hs (by norm_num)

end OMA.W35

-- Candidate certificate for q = 9833.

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  rintro n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, hq, hd⟩
  obtain ⟨hP, h5P, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
  rw [he] at E
  have hodd : ∀ q ∈ ([7321, 7561, 7817, 7841, 7873, 8513, 8761, 9433, 9473, 9497, 9833] : List ℕ), q % 2 = 1 := by decide +kernel
  have hD := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.tpd (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four hd (hodd q hq) h4)
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Remaining case q = 7321.
    sorry
  · -- Remaining case q = 7561.
    sorry
  · -- Remaining case q = 7817.
    sorry
  · -- Remaining case q = 7841.
    sorry
  · exact OMA.W35.w35_k_q7873 hP E hD
  · exact OMA.W35.w35_k_q8513 hP E hD
  · exact OMA.W35.w35_k_q8761 hP E hD
  · exact OMA.W35.w35_k_q9433 hP E hD
  · exact OMA.W35.w35_k_q9473 hP E hD
  · -- Remaining case q = 9497.
    sorry
  · exact OMA.W35.w35_k_q9833 hP E hD
