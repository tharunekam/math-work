import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace A154258.Winning44
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem prime_0 : Nat.Prime 1091 := by
  apply lucas_primality 1091 (2 : ZMod 1091)
  · change (2 : ZMod 1091) ^ 1090 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(5*(109)) := by
      rw [show (2*(5*(109)) : Nat) = 1091-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1091) ^ 545 ≠ 1
      rw [show (2 : ZMod 1091) ^ 545 = 1090 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1091) ^ 218 ≠ 1
      rw [show (2 : ZMod 1091) ^ 218 = 93 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 109 := by norm_num
      have dv : q ∣ 109 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1091) ^ 10 ≠ 1
      rw [show (2 : ZMod 1091) ^ 10 = 1024 by reduce_mod_char]; decide +kernel

theorem prime_1 : Nat.Prime 303299 := by
  apply lucas_primality 303299 (2 : ZMod 303299)
  · change (2 : ZMod 303299) ^ 303298 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(139*(1091)) := by
      rw [show (2*(139*(1091)) : Nat) = 303299-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 303299) ^ 151649 ≠ 1
      rw [show (2 : ZMod 303299) ^ 151649 = 303298 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 139 := by norm_num
      have dv : q ∣ 139 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 303299) ^ 2182 ≠ 1
      rw [show (2 : ZMod 303299) ^ 2182 = 13228 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1091 := prime_0
      have dv : q ∣ 1091 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 303299) ^ 278 ≠ 1
      rw [show (2 : ZMod 303299) ^ 278 = 40994 by reduce_mod_char]; decide +kernel

theorem prime_2 : Nat.Prime 11251 := by
  apply lucas_primality 11251 (13 : ZMod 11251)
  · change (13 : ZMod 11251) ^ 11250 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^2)*((5^4))) := by
      rw [show (2*((3^2)*((5^4))) : Nat) = 11251-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 11251) ^ 5625 ≠ 1
      rw [show (13 : ZMod 11251) ^ 5625 = 11250 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 11251) ^ 3750 ≠ 1
      rw [show (13 : ZMod 11251) ^ 3750 = 1076 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 11251) ^ 2250 ≠ 1
      rw [show (13 : ZMod 11251) ^ 2250 = 1350 by reduce_mod_char]; decide +kernel

theorem prime_3 : Nat.Prime 809 := by
  apply lucas_primality 809 (3 : ZMod 809)
  · change (3 : ZMod 809) ^ 808 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(101) := by
      rw [show ((2^3)*(101) : Nat) = 809-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 809) ^ 404 ≠ 1
      rw [show (3 : ZMod 809) ^ 404 = 808 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 101 := by norm_num
      have dv : q ∣ 101 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 809) ^ 8 ≠ 1
      rw [show (3 : ZMod 809) ^ 8 = 89 by reduce_mod_char]; decide +kernel

theorem prime_4 : Nat.Prime 6473 := by
  apply lucas_primality 6473 (3 : ZMod 6473)
  · change (3 : ZMod 6473) ^ 6472 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(809) := by
      rw [show ((2^3)*(809) : Nat) = 6473-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 6473) ^ 3236 ≠ 1
      rw [show (3 : ZMod 6473) ^ 3236 = 6472 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 809 := prime_3
      have dv : q ∣ 809 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 6473) ^ 8 ≠ 1
      rw [show (3 : ZMod 6473) ^ 8 = 88 by reduce_mod_char]; decide +kernel

theorem prime_5 : Nat.Prime 1449953 := by
  apply lucas_primality 1449953 (3 : ZMod 1449953)
  · change (3 : ZMod 1449953) ^ 1449952 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^5)*(7*(6473)) := by
      rw [show ((2^5)*(7*(6473)) : Nat) = 1449953-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1449953) ^ 724976 ≠ 1
      rw [show (3 : ZMod 1449953) ^ 724976 = 1449952 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1449953) ^ 207136 ≠ 1
      rw [show (3 : ZMod 1449953) ^ 207136 = 1258643 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 6473 := prime_4
      have dv : q ∣ 6473 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1449953) ^ 224 ≠ 1
      rw [show (3 : ZMod 1449953) ^ 224 = 1189314 by reduce_mod_char]; decide +kernel

theorem prime_6 : Nat.Prime 32626842407 := by
  apply lucas_primality 32626842407 (5 : ZMod 32626842407)
  · change (5 : ZMod 32626842407) ^ 32626842406 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(11251*(1449953)) := by
      rw [show (2*(11251*(1449953)) : Nat) = 32626842407-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 32626842407) ^ 16313421203 ≠ 1
      rw [show (5 : ZMod 32626842407) ^ 16313421203 = 32626842406 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 11251 := prime_2
      have dv : q ∣ 11251 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 32626842407) ^ 2899906 ≠ 1
      rw [show (5 : ZMod 32626842407) ^ 2899906 = 28970808237 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1449953 := prime_5
      have dv : q ∣ 1449953 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 32626842407) ^ 22502 ≠ 1
      rw [show (5 : ZMod 32626842407) ^ 22502 = 13327203851 by reduce_mod_char]; decide +kernel

theorem prime_7 : Nat.Prime 1999 := by
  apply lucas_primality 1999 (3 : ZMod 1999)
  · change (3 : ZMod 1999) ^ 1998 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^3)*(37)) := by
      rw [show (2*((3^3)*(37)) : Nat) = 1999-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1999) ^ 999 ≠ 1
      rw [show (3 : ZMod 1999) ^ 999 = 1998 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1999) ^ 666 ≠ 1
      rw [show (3 : ZMod 1999) ^ 666 = 808 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 37 := by norm_num
      have dv : q ∣ 37 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 1999) ^ 54 ≠ 1
      rw [show (3 : ZMod 1999) ^ 54 = 1309 by reduce_mod_char]; decide +kernel

theorem prime_8 : Nat.Prime 313 := by
  apply lucas_primality 313 (10 : ZMod 313)
  · change (10 : ZMod 313) ^ 312 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(3*(13)) := by
      rw [show ((2^3)*(3*(13)) : Nat) = 313-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (10 : ZMod 313) ^ 156 ≠ 1
      rw [show (10 : ZMod 313) ^ 156 = 312 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (10 : ZMod 313) ^ 104 ≠ 1
      rw [show (10 : ZMod 313) ^ 104 = 214 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (10 : ZMod 313) ^ 24 ≠ 1
      rw [show (10 : ZMod 313) ^ 24 = 103 by reduce_mod_char]; decide +kernel

theorem prime_9 : Nat.Prime 433 := by
  apply lucas_primality 433 (5 : ZMod 433)
  · change (5 : ZMod 433) ^ 432 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^4)*((3^3)) := by
      rw [show ((2^4)*((3^3)) : Nat) = 433-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 433) ^ 216 ≠ 1
      rw [show (5 : ZMod 433) ^ 216 = 432 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 433) ^ 144 ≠ 1
      rw [show (5 : ZMod 433) ^ 144 = 198 by reduce_mod_char]; decide +kernel

theorem prime_10 : Nat.Prime 1733 := by
  apply lucas_primality 1733 (2 : ZMod 1733)
  · change (2 : ZMod 1733) ^ 1732 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(433) := by
      rw [show ((2^2)*(433) : Nat) = 1733-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1733) ^ 866 ≠ 1
      rw [show (2 : ZMod 1733) ^ 866 = 1732 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 433 := prime_9
      have dv : q ∣ 433 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1733) ^ 4 ≠ 1
      rw [show (2 : ZMod 1733) ^ 4 = 16 by reduce_mod_char]; decide +kernel

theorem prime_11 : Nat.Prime 3467 := by
  apply lucas_primality 3467 (2 : ZMod 3467)
  · change (2 : ZMod 3467) ^ 3466 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(1733) := by
      rw [show (2*(1733) : Nat) = 3467-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 3467) ^ 1733 ≠ 1
      rw [show (2 : ZMod 3467) ^ 1733 = 3466 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1733 := prime_10
      have dv : q ∣ 1733 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 3467) ^ 2 ≠ 1
      rw [show (2 : ZMod 3467) ^ 2 = 4 by reduce_mod_char]; decide +kernel

theorem prime_12 : Nat.Prime 55808174189 := by
  apply lucas_primality 55808174189 (2 : ZMod 55808174189)
  · change (2 : ZMod 55808174189) ^ 55808174188 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(13*(23*(43*(313*(3467))))) := by
      rw [show ((2^2)*(13*(23*(43*(313*(3467))))) : Nat) = 55808174189-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 27904087094 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 27904087094 = 55808174188 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 4292936476 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 4292936476 = 10251057395 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 23 := by norm_num
      have dv : q ∣ 23 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 2426442356 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 2426442356 = 36919999493 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 43 := by norm_num
      have dv : q ∣ 43 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 1297864516 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 1297864516 = 39701925798 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 313 := prime_8
      have dv : q ∣ 313 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 178300876 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 178300876 = 45542510175 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3467 := prime_11
      have dv : q ∣ 3467 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 55808174189) ^ 16096964 ≠ 1
      rw [show (2 : ZMod 55808174189) ^ 16096964 = 39246165172 by reduce_mod_char]; decide +kernel

theorem prime_13 : Nat.Prime 111616348379 := by
  apply lucas_primality 111616348379 (2 : ZMod 111616348379)
  · change (2 : ZMod 111616348379) ^ 111616348378 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(55808174189) := by
      rw [show (2*(55808174189) : Nat) = 111616348379-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 111616348379) ^ 55808174189 ≠ 1
      rw [show (2 : ZMod 111616348379) ^ 55808174189 = 111616348378 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 55808174189 := prime_12
      have dv : q ∣ 55808174189 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 111616348379) ^ 2 ≠ 1
      rw [show (2 : ZMod 111616348379) ^ 2 = 4 by reduce_mod_char]; decide +kernel

theorem prime_14 : Nat.Prime 446242160819243 := by
  apply lucas_primality 446242160819243 (2 : ZMod 446242160819243)
  · change (2 : ZMod 446242160819243) ^ 446242160819242 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(1999*(111616348379)) := by
      rw [show (2*(1999*(111616348379)) : Nat) = 446242160819243-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 446242160819243) ^ 223121080409621 ≠ 1
      rw [show (2 : ZMod 446242160819243) ^ 223121080409621 = 446242160819242 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1999 := prime_7
      have dv : q ∣ 1999 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 446242160819243) ^ 223232696758 ≠ 1
      rw [show (2 : ZMod 446242160819243) ^ 223232696758 = 215942298825755 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 111616348379 := prime_13
      have dv : q ∣ 111616348379 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 446242160819243) ^ 3998 ≠ 1
      rw [show (2 : ZMod 446242160819243) ^ 3998 = 233645949418900 by reduce_mod_char]; decide +kernel

theorem prime_15 : Nat.Prime 773 := by
  apply lucas_primality 773 (2 : ZMod 773)
  · change (2 : ZMod 773) ^ 772 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(193) := by
      rw [show ((2^2)*(193) : Nat) = 773-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 773) ^ 386 ≠ 1
      rw [show (2 : ZMod 773) ^ 386 = 772 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 193 := by norm_num
      have dv : q ∣ 193 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 773) ^ 4 ≠ 1
      rw [show (2 : ZMod 773) ^ 4 = 16 by reduce_mod_char]; decide +kernel

theorem prime_16 : Nat.Prime 9091 := by
  apply lucas_primality 9091 (3 : ZMod 9091)
  · change (3 : ZMod 9091) ^ 9090 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^2)*(5*(101))) := by
      rw [show (2*((3^2)*(5*(101))) : Nat) = 9091-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 9091) ^ 4545 ≠ 1
      rw [show (3 : ZMod 9091) ^ 4545 = 9090 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 9091) ^ 3030 ≠ 1
      rw [show (3 : ZMod 9091) ^ 3030 = 5702 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 9091) ^ 1818 ≠ 1
      rw [show (3 : ZMod 9091) ^ 1818 = 100 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 101 := by norm_num
      have dv : q ∣ 101 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 9091) ^ 90 ≠ 1
      rw [show (3 : ZMod 9091) ^ 90 = 4329 by reduce_mod_char]; decide +kernel

theorem prime_17 : Nat.Prime 54547 := by
  apply lucas_primality 54547 (3 : ZMod 54547)
  · change (3 : ZMod 54547) ^ 54546 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(9091)) := by
      rw [show (2*(3*(9091)) : Nat) = 54547-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 54547) ^ 27273 ≠ 1
      rw [show (3 : ZMod 54547) ^ 27273 = 54546 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 54547) ^ 18182 ≠ 1
      rw [show (3 : ZMod 54547) ^ 18182 = 42918 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 9091 := prime_16
      have dv : q ∣ 9091 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 54547) ^ 6 ≠ 1
      rw [show (3 : ZMod 54547) ^ 6 = 729 by reduce_mod_char]; decide +kernel

theorem prime_18 : Nat.Prime 2509163 := by
  apply lucas_primality 2509163 (2 : ZMod 2509163)
  · change (2 : ZMod 2509163) ^ 2509162 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(23*(54547)) := by
      rw [show (2*(23*(54547)) : Nat) = 2509163-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 2509163) ^ 1254581 ≠ 1
      rw [show (2 : ZMod 2509163) ^ 1254581 = 2509162 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 23 := by norm_num
      have dv : q ∣ 23 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 2509163) ^ 109094 ≠ 1
      rw [show (2 : ZMod 2509163) ^ 109094 = 1479267 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 54547 := prime_17
      have dv : q ∣ 54547 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 2509163) ^ 46 ≠ 1
      rw [show (2 : ZMod 2509163) ^ 46 = 518260 by reduce_mod_char]; decide +kernel

theorem prime_19 : Nat.Prime 4111 := by
  apply lucas_primality 4111 (12 : ZMod 4111)
  · change (12 : ZMod 4111) ^ 4110 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(5*(137))) := by
      rw [show (2*(3*(5*(137))) : Nat) = 4111-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (12 : ZMod 4111) ^ 2055 ≠ 1
      rw [show (12 : ZMod 4111) ^ 2055 = 4110 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (12 : ZMod 4111) ^ 1370 ≠ 1
      rw [show (12 : ZMod 4111) ^ 1370 = 3055 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (12 : ZMod 4111) ^ 822 ≠ 1
      rw [show (12 : ZMod 4111) ^ 822 = 4070 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 137 := by norm_num
      have dv : q ∣ 137 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (12 : ZMod 4111) ^ 30 ≠ 1
      rw [show (12 : ZMod 4111) ^ 30 = 946 by reduce_mod_char]; decide +kernel

theorem prime_20 : Nat.Prime 1489 := by
  apply lucas_primality 1489 (14 : ZMod 1489)
  · change (14 : ZMod 1489) ^ 1488 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^4)*(3*(31)) := by
      rw [show ((2^4)*(3*(31)) : Nat) = 1489-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (14 : ZMod 1489) ^ 744 ≠ 1
      rw [show (14 : ZMod 1489) ^ 744 = 1488 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (14 : ZMod 1489) ^ 496 ≠ 1
      rw [show (14 : ZMod 1489) ^ 496 = 483 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 31 := by norm_num
      have dv : q ∣ 31 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (14 : ZMod 1489) ^ 48 ≠ 1
      rw [show (14 : ZMod 1489) ^ 48 = 132 by reduce_mod_char]; decide +kernel

theorem prime_21 : Nat.Prime 59561 := by
  apply lucas_primality 59561 (3 : ZMod 59561)
  · change (3 : ZMod 59561) ^ 59560 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(5*(1489)) := by
      rw [show ((2^3)*(5*(1489)) : Nat) = 59561-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 59561) ^ 29780 ≠ 1
      rw [show (3 : ZMod 59561) ^ 29780 = 59560 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 59561) ^ 11912 ≠ 1
      rw [show (3 : ZMod 59561) ^ 11912 = 10669 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1489 := prime_20
      have dv : q ∣ 1489 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 59561) ^ 40 ≠ 1
      rw [show (3 : ZMod 59561) ^ 40 = 20010 by reduce_mod_char]; decide +kernel

theorem prime_22 : Nat.Prime 63662370461 := by
  apply lucas_primality 63662370461 (2 : ZMod 63662370461)
  · change (2 : ZMod 63662370461) ^ 63662370460 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(5*(13*(4111*(59561)))) := by
      rw [show ((2^2)*(5*(13*(4111*(59561)))) : Nat) = 63662370461-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 63662370461) ^ 31831185230 ≠ 1
      rw [show (2 : ZMod 63662370461) ^ 31831185230 = 63662370460 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 63662370461) ^ 12732474092 ≠ 1
      rw [show (2 : ZMod 63662370461) ^ 12732474092 = 43803254686 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 63662370461) ^ 4897105420 ≠ 1
      rw [show (2 : ZMod 63662370461) ^ 4897105420 = 26010798470 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 4111 := prime_19
      have dv : q ∣ 4111 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 63662370461) ^ 15485860 ≠ 1
      rw [show (2 : ZMod 63662370461) ^ 15485860 = 1834968323 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 59561 := prime_21
      have dv : q ∣ 59561 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 63662370461) ^ 1068860 ≠ 1
      rw [show (2 : ZMod 63662370461) ^ 1068860 = 26604864962 by reduce_mod_char]; decide +kernel

theorem prime_23 : Nat.Prime 62233139516786477839657 := by
  apply lucas_primality 62233139516786477839657 (13 : ZMod 62233139516786477839657)
  · change (13 : ZMod 62233139516786477839657) ^ 62233139516786477839656 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*((3^2)*(7*(773*(2509163*(63662370461))))) := by
      rw [show ((2^3)*((3^2)*(7*(773*(2509163*(63662370461))))) : Nat) = 62233139516786477839657-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 31116569758393238919828 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 31116569758393238919828 = 62233139516786477839656 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 20744379838928825946552 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 20744379838928825946552 = 30331043948260903000461 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 8890448502398068262808 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 8890448502398068262808 = 9193920765840182865589 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 773 := prime_15
      have dv : q ∣ 773 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 80508589284329208072 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 80508589284329208072 = 10215981038593093725371 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 2509163 := prime_18
      have dv : q ∣ 2509163 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 24802350232641912 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 24802350232641912 = 15993618893692428930484 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 63662370461 := prime_22
      have dv : q ∣ 63662370461 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 62233139516786477839657) ^ 977549831496 ≠ 1
      rw [show (13 : ZMod 62233139516786477839657) ^ 977549831496 = 43710929951419983593684 by reduce_mod_char]; decide +kernel

theorem prime_24 : Nat.Prime 13219020110607239790425015834663120953877 := by
  apply lucas_primality 13219020110607239790425015834663120953877 (2 : ZMod 13219020110607239790425015834663120953877)
  · change (2 : ZMod 13219020110607239790425015834663120953877) ^ 13219020110607239790425015834663120953876 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(7*(17*(446242160819243*(62233139516786477839657)))) := by
      rw [show ((2^2)*(7*(17*(446242160819243*(62233139516786477839657)))) : Nat) = 13219020110607239790425015834663120953877-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 13219020110607239790425015834663120953877) ^ 6609510055303619895212507917331560476938 ≠ 1
      rw [show (2 : ZMod 13219020110607239790425015834663120953877) ^ 6609510055303619895212507917331560476938 = 13219020110607239790425015834663120953876 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 13219020110607239790425015834663120953877) ^ 1888431444372462827203573690666160136268 ≠ 1
      rw [show (2 : ZMod 13219020110607239790425015834663120953877) ^ 1888431444372462827203573690666160136268 = 12954202014543295254660067440759827385789 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 17 := by norm_num
      have dv : q ∣ 17 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 13219020110607239790425015834663120953877) ^ 777589418271014105319118578509595350228 ≠ 1
      rw [show (2 : ZMod 13219020110607239790425015834663120953877) ^ 777589418271014105319118578509595350228 = 1371963216940272200965751526167189786296 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 446242160819243 := prime_14
      have dv : q ∣ 446242160819243 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 13219020110607239790425015834663120953877) ^ 29622974409990363451676732 ≠ 1
      rw [show (2 : ZMod 13219020110607239790425015834663120953877) ^ 29622974409990363451676732 = 11911459397758983163605723115005196091537 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 62233139516786477839657 := prime_23
      have dv : q ∣ 62233139516786477839657 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 13219020110607239790425015834663120953877) ^ 212411268549959668 ≠ 1
      rw [show (2 : ZMod 13219020110607239790425015834663120953877) ^ 212411268549959668 = 3267275361430243196707754979756296118597 by reduce_mod_char]; decide +kernel

theorem prime_25 : Nat.Prime 4185961843385160799045641645025001157322939903250285976353 := by
  apply lucas_primality 4185961843385160799045641645025001157322939903250285976353 (3 : ZMod 4185961843385160799045641645025001157322939903250285976353)
  · change (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 4185961843385160799045641645025001157322939903250285976352 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^5)*(303299*(32626842407*(13219020110607239790425015834663120953877))) := by
      rw [show ((2^5)*(303299*(32626842407*(13219020110607239790425015834663120953877))) : Nat) = 4185961843385160799045641645025001157322939903250285976353-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 2092980921692580399522820822512500578661469951625142988176 ≠ 1
      rw [show (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 2092980921692580399522820822512500578661469951625142988176 = 4185961843385160799045641645025001157322939903250285976352 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 303299 := prime_1
      have dv : q ∣ 303299 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 13801436349559875894894614374017062889501580629182048 ≠ 1
      rw [show (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 13801436349559875894894614374017062889501580629182048 = 2922239354522327320267735837217082740239900888049547866512 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 32626842407 := prime_6
      have dv : q ∣ 32626842407 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 128298098576866087078275740084399677510078087136 ≠ 1
      rw [show (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 128298098576866087078275740084399677510078087136 = 730491387795784093623726294988629074787869183654382036977 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13219020110607239790425015834663120953877 := prime_24
      have dv : q ∣ 13219020110607239790425015834663120953877 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 316662037606422176 ≠ 1
      rw [show (3 : ZMod 4185961843385160799045641645025001157322939903250285976353) ^ 316662037606422176 = 2754951443573032504817591266364660675607717000040356214832 by reduce_mod_char]; decide +kernel

theorem prime_26 : Nat.Prime 47996238496254253721857327101856663269864828930667779004863499 := by
  apply lucas_primality 47996238496254253721857327101856663269864828930667779004863499 (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499)
  · change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 47996238496254253721857327101856663269864828930667779004863498 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^2)*((7^2)*(13*(4185961843385160799045641645025001157322939903250285976353)))) := by
      rw [show (2*((3^2)*((7^2)*(13*(4185961843385160799045641645025001157322939903250285976353)))) : Nat) = 47996238496254253721857327101856663269864828930667779004863499-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 23998119248127126860928663550928331634932414465333889502431749 ≠ 1
      rw [show (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 23998119248127126860928663550928331634932414465333889502431749 = 47996238496254253721857327101856663269864828930667779004863498 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 15998746165418084573952442367285554423288276310222593001621166 ≠ 1
      rw [show (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 15998746165418084573952442367285554423288276310222593001621166 = 20312769307061273606628514410918445391282090178270257865555405 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 6856605499464893388836761014550951895694975561523968429266214 ≠ 1
      rw [show (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 6856605499464893388836761014550951895694975561523968429266214 = 14533525665788638770082601860931315957226347823892347021485116 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 3692018345865711824758255930912051020758832994666752231143346 ≠ 1
      rw [show (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 3692018345865711824758255930912051020758832994666752231143346 = 11994576327771162128015763474445800849602608083772598429678030 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 4185961843385160799045641645025001157322939903250285976353 := prime_25
      have dv : q ∣ 4185961843385160799045641645025001157322939903250285976353 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 11466 ≠ 1
      rw [show (3 : ZMod 47996238496254253721857327101856663269864828930667779004863499) ^ 11466 = 11390544123923590468634610709364364789692504231544966938415310 by reduce_mod_char]; decide +kernel

theorem prime_27 : Nat.Prime 5821 := by
  apply lucas_primality 5821 (6 : ZMod 5821)
  · change (6 : ZMod 5821) ^ 5820 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(3*(5*(97))) := by
      rw [show ((2^2)*(3*(5*(97))) : Nat) = 5821-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 5821) ^ 2910 ≠ 1
      rw [show (6 : ZMod 5821) ^ 2910 = 5820 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 5821) ^ 1940 ≠ 1
      rw [show (6 : ZMod 5821) ^ 1940 = 2148 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 5821) ^ 1164 ≠ 1
      rw [show (6 : ZMod 5821) ^ 1164 = 226 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 97 := by norm_num
      have dv : q ∣ 97 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 5821) ^ 60 ≠ 1
      rw [show (6 : ZMod 5821) ^ 60 = 2469 by reduce_mod_char]; decide +kernel

theorem prime_28 : Nat.Prime 3109 := by
  apply lucas_primality 3109 (6 : ZMod 3109)
  · change (6 : ZMod 3109) ^ 3108 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(3*(7*(37))) := by
      rw [show ((2^2)*(3*(7*(37))) : Nat) = 3109-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 3109) ^ 1554 ≠ 1
      rw [show (6 : ZMod 3109) ^ 1554 = 3108 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 3109) ^ 1036 ≠ 1
      rw [show (6 : ZMod 3109) ^ 1036 = 2023 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 3109) ^ 444 ≠ 1
      rw [show (6 : ZMod 3109) ^ 444 = 1652 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 37 := by norm_num
      have dv : q ∣ 37 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 3109) ^ 84 ≠ 1
      rw [show (6 : ZMod 3109) ^ 84 = 621 by reduce_mod_char]; decide +kernel

theorem prime_29 : Nat.Prime 596929 := by
  apply lucas_primality 596929 (13 : ZMod 596929)
  · change (13 : ZMod 596929) ^ 596928 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^6)*(3*(3109)) := by
      rw [show ((2^6)*(3*(3109)) : Nat) = 596929-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 596929) ^ 298464 ≠ 1
      rw [show (13 : ZMod 596929) ^ 298464 = 596928 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 596929) ^ 198976 ≠ 1
      rw [show (13 : ZMod 596929) ^ 198976 = 364262 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3109 := prime_28
      have dv : q ∣ 3109 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (13 : ZMod 596929) ^ 192 ≠ 1
      rw [show (13 : ZMod 596929) ^ 192 = 320558 by reduce_mod_char]; decide +kernel

theorem prime_30 : Nat.Prime 877 := by
  apply lucas_primality 877 (2 : ZMod 877)
  · change (2 : ZMod 877) ^ 876 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(3*(73)) := by
      rw [show ((2^2)*(3*(73)) : Nat) = 877-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 877) ^ 438 ≠ 1
      rw [show (2 : ZMod 877) ^ 438 = 876 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 877) ^ 292 ≠ 1
      rw [show (2 : ZMod 877) ^ 292 = 594 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 73 := by norm_num
      have dv : q ∣ 73 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 877) ^ 12 ≠ 1
      rw [show (2 : ZMod 877) ^ 12 = 588 by reduce_mod_char]; decide +kernel

theorem prime_31 : Nat.Prime 13313 := by
  apply lucas_primality 13313 (3 : ZMod 13313)
  · change (3 : ZMod 13313) ^ 13312 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^10)*(13) := by
      rw [show ((2^10)*(13) : Nat) = 13313-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 13313) ^ 6656 ≠ 1
      rw [show (3 : ZMod 13313) ^ 6656 = 13312 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 13313) ^ 1024 ≠ 1
      rw [show (3 : ZMod 13313) ^ 1024 = 12254 by reduce_mod_char]; decide +kernel

theorem prime_32 : Nat.Prime 26627 := by
  apply lucas_primality 26627 (2 : ZMod 26627)
  · change (2 : ZMod 26627) ^ 26626 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(13313) := by
      rw [show (2*(13313) : Nat) = 26627-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 26627) ^ 13313 ≠ 1
      rw [show (2 : ZMod 26627) ^ 13313 = 26626 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13313 := prime_31
      have dv : q ∣ 13313 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 26627) ^ 2 ≠ 1
      rw [show (2 : ZMod 26627) ^ 2 = 4 by reduce_mod_char]; decide +kernel

theorem prime_33 : Nat.Prime 643 := by
  apply lucas_primality 643 (11 : ZMod 643)
  · change (11 : ZMod 643) ^ 642 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(107)) := by
      rw [show (2*(3*(107)) : Nat) = 643-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 643) ^ 321 ≠ 1
      rw [show (11 : ZMod 643) ^ 321 = 642 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 643) ^ 214 ≠ 1
      rw [show (11 : ZMod 643) ^ 214 = 465 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 107 := by norm_num
      have dv : q ∣ 107 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 643) ^ 6 ≠ 1
      rw [show (11 : ZMod 643) ^ 6 = 96 by reduce_mod_char]; decide +kernel

theorem prime_34 : Nat.Prime 106739 := by
  apply lucas_primality 106739 (2 : ZMod 106739)
  · change (2 : ZMod 106739) ^ 106738 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(83*(643)) := by
      rw [show (2*(83*(643)) : Nat) = 106739-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 106739) ^ 53369 ≠ 1
      rw [show (2 : ZMod 106739) ^ 53369 = 106738 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 83 := by norm_num
      have dv : q ∣ 83 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 106739) ^ 1286 ≠ 1
      rw [show (2 : ZMod 106739) ^ 1286 = 81899 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 643 := prime_33
      have dv : q ∣ 643 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 106739) ^ 166 ≠ 1
      rw [show (2 : ZMod 106739) ^ 166 = 94926 by reduce_mod_char]; decide +kernel

theorem prime_35 : Nat.Prime 1494347 := by
  apply lucas_primality 1494347 (2 : ZMod 1494347)
  · change (2 : ZMod 1494347) ^ 1494346 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(7*(106739)) := by
      rw [show (2*(7*(106739)) : Nat) = 1494347-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1494347) ^ 747173 ≠ 1
      rw [show (2 : ZMod 1494347) ^ 747173 = 1494346 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1494347) ^ 213478 ≠ 1
      rw [show (2 : ZMod 1494347) ^ 213478 = 168019 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 106739 := prime_34
      have dv : q ∣ 106739 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 1494347) ^ 14 ≠ 1
      rw [show (2 : ZMod 1494347) ^ 14 = 16384 by reduce_mod_char]; decide +kernel

theorem prime_36 : Nat.Prime 36821 := by
  apply lucas_primality 36821 (2 : ZMod 36821)
  · change (2 : ZMod 36821) ^ 36820 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(5*(7*(263))) := by
      rw [show ((2^2)*(5*(7*(263))) : Nat) = 36821-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 36821) ^ 18410 ≠ 1
      rw [show (2 : ZMod 36821) ^ 18410 = 36820 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 36821) ^ 7364 ≠ 1
      rw [show (2 : ZMod 36821) ^ 7364 = 9520 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 36821) ^ 5260 ≠ 1
      rw [show (2 : ZMod 36821) ^ 5260 = 25468 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 263 := by norm_num
      have dv : q ∣ 263 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 36821) ^ 140 ≠ 1
      rw [show (2 : ZMod 36821) ^ 140 = 18420 by reduce_mod_char]; decide +kernel

theorem prime_37 : Nat.Prime 449 := by
  apply lucas_primality 449 (3 : ZMod 449)
  · change (3 : ZMod 449) ^ 448 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^6)*(7) := by
      rw [show ((2^6)*(7) : Nat) = 449-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 449) ^ 224 ≠ 1
      rw [show (3 : ZMod 449) ^ 224 = 448 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 449) ^ 64 ≠ 1
      rw [show (3 : ZMod 449) ^ 64 = 324 by reduce_mod_char]; decide +kernel

theorem prime_38 : Nat.Prime 18859 := by
  apply lucas_primality 18859 (2 : ZMod 18859)
  · change (2 : ZMod 18859) ^ 18858 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(7*(449))) := by
      rw [show (2*(3*(7*(449))) : Nat) = 18859-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18859) ^ 9429 ≠ 1
      rw [show (2 : ZMod 18859) ^ 9429 = 18858 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18859) ^ 6286 ≠ 1
      rw [show (2 : ZMod 18859) ^ 6286 = 16293 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18859) ^ 2694 ≠ 1
      rw [show (2 : ZMod 18859) ^ 2694 = 1869 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 449 := prime_37
      have dv : q ∣ 449 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18859) ^ 42 ≠ 1
      rw [show (2 : ZMod 18859) ^ 42 = 16815 by reduce_mod_char]; decide +kernel

theorem prime_39 : Nat.Prime 75437 := by
  apply lucas_primality 75437 (2 : ZMod 75437)
  · change (2 : ZMod 75437) ^ 75436 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(18859) := by
      rw [show ((2^2)*(18859) : Nat) = 75437-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 75437) ^ 37718 ≠ 1
      rw [show (2 : ZMod 75437) ^ 37718 = 75436 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 18859 := prime_38
      have dv : q ∣ 18859 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 75437) ^ 4 ≠ 1
      rw [show (2 : ZMod 75437) ^ 4 = 16 by reduce_mod_char]; decide +kernel

theorem prime_40 : Nat.Prime 3319229 := by
  apply lucas_primality 3319229 (2 : ZMod 3319229)
  · change (2 : ZMod 3319229) ^ 3319228 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(11*(75437)) := by
      rw [show ((2^2)*(11*(75437)) : Nat) = 3319229-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 3319229) ^ 1659614 ≠ 1
      rw [show (2 : ZMod 3319229) ^ 1659614 = 3319228 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 3319229) ^ 301748 ≠ 1
      rw [show (2 : ZMod 3319229) ^ 301748 = 957459 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 75437 := prime_39
      have dv : q ∣ 75437 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 3319229) ^ 44 ≠ 1
      rw [show (2 : ZMod 3319229) ^ 44 = 167638 by reduce_mod_char]; decide +kernel

theorem prime_41 : Nat.Prime 6638459 := by
  apply lucas_primality 6638459 (2 : ZMod 6638459)
  · change (2 : ZMod 6638459) ^ 6638458 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3319229) := by
      rw [show (2*(3319229) : Nat) = 6638459-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 6638459) ^ 3319229 ≠ 1
      rw [show (2 : ZMod 6638459) ^ 3319229 = 6638458 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3319229 := prime_40
      have dv : q ∣ 3319229 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 6638459) ^ 2 ≠ 1
      rw [show (2 : ZMod 6638459) ^ 2 = 4 by reduce_mod_char]; decide +kernel

theorem prime_42 : Nat.Prime 212430689 := by
  apply lucas_primality 212430689 (3 : ZMod 212430689)
  · change (3 : ZMod 212430689) ^ 212430688 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^5)*(6638459) := by
      rw [show ((2^5)*(6638459) : Nat) = 212430689-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 212430689) ^ 106215344 ≠ 1
      rw [show (3 : ZMod 212430689) ^ 106215344 = 212430688 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 6638459 := prime_41
      have dv : q ∣ 6638459 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 212430689) ^ 32 ≠ 1
      rw [show (3 : ZMod 212430689) ^ 32 = 34546181 by reduce_mod_char]; decide +kernel

theorem prime_43 : Nat.Prime 4248613781 := by
  apply lucas_primality 4248613781 (2 : ZMod 4248613781)
  · change (2 : ZMod 4248613781) ^ 4248613780 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(5*(212430689)) := by
      rw [show ((2^2)*(5*(212430689)) : Nat) = 4248613781-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 4248613781) ^ 2124306890 ≠ 1
      rw [show (2 : ZMod 4248613781) ^ 2124306890 = 4248613780 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 4248613781) ^ 849722756 ≠ 1
      rw [show (2 : ZMod 4248613781) ^ 849722756 = 1239203104 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 212430689 := prime_42
      have dv : q ∣ 212430689 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 4248613781) ^ 20 ≠ 1
      rw [show (2 : ZMod 4248613781) ^ 20 = 1048576 by reduce_mod_char]; decide +kernel

theorem prime_44 : Nat.Prime 7509033985449649 := by
  apply lucas_primality 7509033985449649 (17 : ZMod 7509033985449649)
  · change (17 : ZMod 7509033985449649) ^ 7509033985449648 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^4)*(3*(36821*(4248613781))) := by
      rw [show ((2^4)*(3*(36821*(4248613781))) : Nat) = 7509033985449649-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (17 : ZMod 7509033985449649) ^ 3754516992724824 ≠ 1
      rw [show (17 : ZMod 7509033985449649) ^ 3754516992724824 = 7509033985449648 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (17 : ZMod 7509033985449649) ^ 2503011328483216 ≠ 1
      rw [show (17 : ZMod 7509033985449649) ^ 2503011328483216 = 2936789677139334 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 36821 := prime_36
      have dv : q ∣ 36821 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (17 : ZMod 7509033985449649) ^ 203933461488 ≠ 1
      rw [show (17 : ZMod 7509033985449649) ^ 203933461488 = 6876985476650743 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 4248613781 := prime_43
      have dv : q ∣ 4248613781 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (17 : ZMod 7509033985449649) ^ 1767408 ≠ 1
      rw [show (17 : ZMod 7509033985449649) ^ 1767408 = 2698016263830093 by reduce_mod_char]; decide +kernel

theorem prime_45 : Nat.Prime 8863 := by
  apply lucas_primality 8863 (3 : ZMod 8863)
  · change (3 : ZMod 8863) ^ 8862 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(7*(211))) := by
      rw [show (2*(3*(7*(211))) : Nat) = 8863-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 8863) ^ 4431 ≠ 1
      rw [show (3 : ZMod 8863) ^ 4431 = 8862 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 8863) ^ 2954 ≠ 1
      rw [show (3 : ZMod 8863) ^ 2954 = 7401 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 8863) ^ 1266 ≠ 1
      rw [show (3 : ZMod 8863) ^ 1266 = 8618 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 211 := by norm_num
      have dv : q ∣ 211 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 8863) ^ 42 ≠ 1
      rw [show (3 : ZMod 8863) ^ 42 = 2371 by reduce_mod_char]; decide +kernel

theorem prime_46 : Nat.Prime 431 := by
  apply lucas_primality 431 (7 : ZMod 431)
  · change (7 : ZMod 431) ^ 430 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(5*(43)) := by
      rw [show (2*(5*(43)) : Nat) = 431-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 431) ^ 215 ≠ 1
      rw [show (7 : ZMod 431) ^ 215 = 430 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 431) ^ 86 ≠ 1
      rw [show (7 : ZMod 431) ^ 86 = 95 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 43 := by norm_num
      have dv : q ∣ 43 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 431) ^ 10 ≠ 1
      rw [show (7 : ZMod 431) ^ 10 = 4 by reduce_mod_char]; decide +kernel

theorem prime_47 : Nat.Prime 3449 := by
  apply lucas_primality 3449 (3 : ZMod 3449)
  · change (3 : ZMod 3449) ^ 3448 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(431) := by
      rw [show ((2^3)*(431) : Nat) = 3449-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 3449) ^ 1724 ≠ 1
      rw [show (3 : ZMod 3449) ^ 1724 = 3448 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 431 := prime_46
      have dv : q ∣ 431 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 3449) ^ 8 ≠ 1
      rw [show (3 : ZMod 3449) ^ 8 = 3112 by reduce_mod_char]; decide +kernel

theorem prime_48 : Nat.Prime 379391 := by
  apply lucas_primality 379391 (11 : ZMod 379391)
  · change (11 : ZMod 379391) ^ 379390 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(5*(11*(3449))) := by
      rw [show (2*(5*(11*(3449))) : Nat) = 379391-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 379391) ^ 189695 ≠ 1
      rw [show (11 : ZMod 379391) ^ 189695 = 379390 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 379391) ^ 75878 ≠ 1
      rw [show (11 : ZMod 379391) ^ 75878 = 196777 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 379391) ^ 34490 ≠ 1
      rw [show (11 : ZMod 379391) ^ 34490 = 343362 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3449 := prime_47
      have dv : q ∣ 3449 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 379391) ^ 110 ≠ 1
      rw [show (11 : ZMod 379391) ^ 110 = 309305 by reduce_mod_char]; decide +kernel

theorem prime_49 : Nat.Prime 483229 := by
  apply lucas_primality 483229 (2 : ZMod 483229)
  · change (2 : ZMod 483229) ^ 483228 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*((3^2)*(31*(433))) := by
      rw [show ((2^2)*((3^2)*(31*(433))) : Nat) = 483229-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 483229) ^ 241614 ≠ 1
      rw [show (2 : ZMod 483229) ^ 241614 = 483228 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 483229) ^ 161076 ≠ 1
      rw [show (2 : ZMod 483229) ^ 161076 = 188238 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 31 := by norm_num
      have dv : q ∣ 31 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 483229) ^ 15588 ≠ 1
      rw [show (2 : ZMod 483229) ^ 15588 = 377141 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 433 := prime_9
      have dv : q ∣ 433 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 483229) ^ 1116 ≠ 1
      rw [show (2 : ZMod 483229) ^ 1116 = 159543 by reduce_mod_char]; decide +kernel

theorem prime_50 : Nat.Prime 1356907033 := by
  apply lucas_primality 1356907033 (7 : ZMod 1356907033)
  · change (7 : ZMod 1356907033) ^ 1356907032 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*((3^3)*(13*(483229))) := by
      rw [show ((2^3)*((3^3)*(13*(483229))) : Nat) = 1356907033-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 1356907033) ^ 678453516 ≠ 1
      rw [show (7 : ZMod 1356907033) ^ 678453516 = 1356907032 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 1356907033) ^ 452302344 ≠ 1
      rw [show (7 : ZMod 1356907033) ^ 452302344 = 927492170 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 1356907033) ^ 104377464 ≠ 1
      rw [show (7 : ZMod 1356907033) ^ 104377464 = 210137871 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 483229 := prime_49
      have dv : q ∣ 483229 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 1356907033) ^ 2808 ≠ 1
      rw [show (7 : ZMod 1356907033) ^ 2808 = 40687901 by reduce_mod_char]; decide +kernel

theorem prime_51 : Nat.Prime 2659537784681 := by
  apply lucas_primality 2659537784681 (11 : ZMod 2659537784681)
  · change (11 : ZMod 2659537784681) ^ 2659537784680 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(5*((7^2)*(1356907033))) := by
      rw [show ((2^3)*(5*((7^2)*(1356907033))) : Nat) = 2659537784681-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 2659537784681) ^ 1329768892340 ≠ 1
      rw [show (11 : ZMod 2659537784681) ^ 1329768892340 = 2659537784680 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 2659537784681) ^ 531907556936 ≠ 1
      rw [show (11 : ZMod 2659537784681) ^ 531907556936 = 365723109697 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 2659537784681) ^ 379933969240 ≠ 1
      rw [show (11 : ZMod 2659537784681) ^ 379933969240 = 2568533853131 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1356907033 := prime_50
      have dv : q ∣ 1356907033 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 2659537784681) ^ 1960 ≠ 1
      rw [show (11 : ZMod 2659537784681) ^ 1960 = 637064034674 by reduce_mod_char]; decide +kernel

theorem prime_52 : Nat.Prime 6385165378353869426375323 := by
  apply lucas_primality 6385165378353869426375323 (7 : ZMod 6385165378353869426375323)
  · change (7 : ZMod 6385165378353869426375323) ^ 6385165378353869426375322 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(7*(17*(8863*(379391*(2659537784681)))))) := by
      rw [show (2*(3*(7*(17*(8863*(379391*(2659537784681)))))) : Nat) = 6385165378353869426375323-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 3192582689176934713187661 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 3192582689176934713187661 = 6385165378353869426375322 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 2128388459451289808791774 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 2128388459451289808791774 = 6107553793373893489747030 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 912166482621981346625046 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 912166482621981346625046 = 1284367338385841933020746 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 17 := by norm_num
      have dv : q ∣ 17 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 375597963432580554492666 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 375597963432580554492666 = 1592266565073906090264238 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 8863 := prime_45
      have dv : q ∣ 8863 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 720429355562887219494 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 720429355562887219494 = 3980402360266058476864246 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 379391 := prime_48
      have dv : q ∣ 379391 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 16830039137338179942 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 16830039137338179942 = 327280097172954741488921 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 2659537784681 := prime_51
      have dv : q ∣ 2659537784681 := h6
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (7 : ZMod 6385165378353869426375323) ^ 2400855297162 ≠ 1
      rw [show (7 : ZMod 6385165378353869426375323) ^ 2400855297162 = 4578848118322898217540370 by reduce_mod_char]; decide +kernel

theorem prime_53 : Nat.Prime 1289674702966669907125651512477119545356125506243 := by
  apply lucas_primality 1289674702966669907125651512477119545356125506243 (5 : ZMod 1289674702966669907125651512477119545356125506243)
  · change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 1289674702966669907125651512477119545356125506242 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^2)*(1494347*(7509033985449649*(6385165378353869426375323)))) := by
      rw [show (2*((3^2)*(1494347*(7509033985449649*(6385165378353869426375323)))) : Nat) = 1289674702966669907125651512477119545356125506243-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 644837351483334953562825756238559772678062753121 ≠ 1
      rw [show (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 644837351483334953562825756238559772678062753121 = 1289674702966669907125651512477119545356125506242 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 429891567655556635708550504159039848452041835414 ≠ 1
      rw [show (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 429891567655556635708550504159039848452041835414 = 85679658724703586263320943196063090850095120810 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1494347 := prime_35
      have dv : q ∣ 1494347 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 863035628917962097910091506508943067009286 ≠ 1
      rw [show (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 863035628917962097910091506508943067009286 = 1185128742007250089663533522029530412391445133353 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7509033985449649 := prime_44
      have dv : q ∣ 7509033985449649 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 171749749097645454882522326383458 ≠ 1
      rw [show (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 171749749097645454882522326383458 = 1014946213049396066673086644331270502344232998609 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 6385165378353869426375323 := prime_52
      have dv : q ∣ 6385165378353869426375323 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 201979843362985079415654 ≠ 1
      rw [show (5 : ZMod 1289674702966669907125651512477119545356125506243) ^ 201979843362985079415654 = 927484279824063417541892863033319533995337876999 by reduce_mod_char]; decide +kernel

theorem prime_54 : Nat.Prime 45897283282270851857108524719271813298937472209434827629829 := by
  apply lucas_primality 45897283282270851857108524719271813298937472209434827629829 (6 : ZMod 45897283282270851857108524719271813298937472209434827629829)
  · change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 45897283282270851857108524719271813298937472209434827629828 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(3*(127*(877*(26627*(1289674702966669907125651512477119545356125506243))))) := by
      rw [show ((2^2)*(3*(127*(877*(26627*(1289674702966669907125651512477119545356125506243))))) : Nat) = 45897283282270851857108524719271813298937472209434827629829-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 22948641641135425928554262359635906649468736104717413814914 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 22948641641135425928554262359635906649468736104717413814914 = 45897283282270851857108524719271813298937472209434827629828 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 15299094427423617285702841573090604432979157403144942543276 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 15299094427423617285702841573090604432979157403144942543276 = 19465893082745224731375945675854463152678719132440303073886 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 127 := by norm_num
      have dv : q ∣ 127 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 361395931356463400449673422986392230700295056767203367164 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 361395931356463400449673422986392230700295056767203367164 = 14171668530413235995816148023221276360793730498350886584001 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 877 := prime_30
      have dv : q ∣ 877 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 52334416513421723896360917581837871492517072074612118164 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 52334416513421723896360917581837871492517072074612118164 = 15566198562970944918848248401612026590909834312884879106154 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 26627 := prime_32
      have dv : q ∣ 26627 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 1723712144900696731028975277698269174106638833118069164 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 1723712144900696731028975277698269174106638833118069164 = 17855906994073623329180439348198196009479489487211097400682 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 1289674702966669907125651512477119545356125506243 := prime_53
      have dv : q ∣ 1289674702966669907125651512477119545356125506243 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 35588263596 ≠ 1
      rw [show (6 : ZMod 45897283282270851857108524719271813298937472209434827629829) ^ 35588263596 = 15840902822670912565754429082069154520720716686815924605248 by reduce_mod_char]; decide +kernel

theorem prime_55 : Nat.Prime 153890785383790923831110635019927925892112655567638002234196418430247710346899 := by
  apply lucas_primality 153890785383790923831110635019927925892112655567638002234196418430247710346899 (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899)
  · change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 153890785383790923831110635019927925892112655567638002234196418430247710346898 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^4)*((7^2)*(11*(43*(257*(5821*(596929*(45897283282270851857108524719271813298937472209434827629829)))))))) := by
      rw [show (2*((3^4)*((7^2)*(11*(43*(257*(5821*(596929*(45897283282270851857108524719271813298937472209434827629829)))))))) : Nat) = 153890785383790923831110635019927925892112655567638002234196418430247710346899-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 76945392691895461915555317509963962946056327783819001117098209215123855173449 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 76945392691895461915555317509963962946056327783819001117098209215123855173449 = 153890785383790923831110635019927925892112655567638002234196418430247710346898 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 51296928461263641277036878339975975297370885189212667411398806143415903448966 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 51296928461263641277036878339975975297370885189212667411398806143415903448966 = 147092907544382551865871828549073995744925342237334302389804719858378802187069 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 21984397911970131975872947859989703698873236509662571747742345490035387192414 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 21984397911970131975872947859989703698873236509662571747742345490035387192414 = 118259080562199770621379141585052097437642792771711327079127390394881605423935 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 13990071398526447621010057729084356899282968687967091112199674402749791849718 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 13990071398526447621010057729084356899282968687967091112199674402749791849718 = 60065354274166828924996545410505217177880183449081004751072044338492204180080 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 43 := by norm_num
      have dv : q ∣ 43 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 3578855474041649391421177558602975020746805943433441912423172521633667682486 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 3578855474041649391421177558602975020746805943433441912423172521633667682486 = 24047161069399038097180792288358811196513317930564406995613241999127623541708 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 257 := by norm_num
      have dv : q ∣ 257 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 598796830287124217241675622645633952887597881586140086514382951090458016914 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 598796830287124217241675622645633952887597881586140086514382951090458016914 = 107976629840224222126941015240475713031420571934992560904254615509334543827538 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 5821 := prime_27
      have dv : q ∣ 5821 := h6
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 26437173232054788495294732008233624101032924852712249138326132697173631738 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 26437173232054788495294732008233624101032924852712249138326132697173631738 = 1752630399015780566526549815387387116216145374870067865337936908290581793418 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 596929 := prime_29
      have dv : q ∣ 596929 := h7
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 257804169983014602793817413829664710362727653653345711523810065234303762 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 257804169983014602793817413829664710362727653653345711523810065234303762 = 52810945259419359749064958003918073309927693865356550168083071896658359909601 by reduce_mod_char]; decide +kernel
    · have f : Nat.Prime 45897283282270851857108524719271813298937472209434827629829 := prime_54
      have dv : q ∣ 45897283282270851857108524719271813298937472209434827629829 := h8
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 3352938875213027562 ≠ 1
      rw [show (2 : ZMod 153890785383790923831110635019927925892112655567638002234196418430247710346899) ^ 3352938875213027562 = 45506501675291081333940750980897036643854112901000031961915670572994249153675 by reduce_mod_char]; decide +kernel

theorem winning_0 : Nat.Prime 47996238496254253721857327101856663269864828930667779004863499 := prime_26
theorem winning_1 : Nat.Prime 153890785383790923831110635019927925892112655567638002234196418430247710346899 := prime_55

end A154258.Winning44
#print axioms A154258.Winning44.winning_0
#print axioms A154258.Winning44.winning_1
