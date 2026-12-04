import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main



set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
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
