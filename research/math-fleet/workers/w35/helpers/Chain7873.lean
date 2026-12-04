import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
