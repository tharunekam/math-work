import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace A154258.RareInputs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def factorAt (table : List (List Nat)) (s t : Nat) : Nat :=
  let row := (table[s]?).getD []
  (row[t]?).getD 0

def checked (n S T : Nat) (table : List (List Nat)) : Bool :=
  (List.range S).all fun s => (List.range T).all fun t =>
    let d := factorAt table s t
    let r := n-(Nat.fastFib s+Nat.fastFib t^2)
    decide (1<s → 1<t → (Nat.fastFib s%2=1 ∨ Nat.fastFib t%2=1) →
      r%2=1 → 2<r → 1<d ∧ d<r ∧ d∣r)

private theorem mod_of_odd {x : Nat} (h : Odd x) : x%2=1 := by
  obtain ⟨k,hk⟩ := h
  omega

theorem lower_bound {n S T : Nat} (table : List (List Nat))
    (stop : n ≤ Nat.fastFib T ^ 2) (ok : checked n S T table = true)
    {p s t : Nat} (hp : p.Prime) (odd : Odd p) (hs : 1 < s) (ht : 1 < t)
    (eligible : Odd (Nat.fib s) ∨ Odd (Nat.fib t)) (sum : p+Nat.fib s+Nat.fib t^2=n) :
    S ≤ s := by
  by_contra! early
  have positive := hp.pos
  have tt : t<T := by
    by_contra! late
    have mono := Nat.pow_le_pow_left (Nat.fib_mono late) 2
    rw [Nat.fastFib_eq] at stop
    omega
  have cell := List.all_eq_true.mp (List.all_eq_true.mp ok s (List.mem_range.mpr early)) t
    (List.mem_range.mpr tt)
  let d := factorAt table s t
  have step : 1<s → 1<t → (Nat.fastFib s%2=1 ∨ Nat.fastFib t%2=1) →
      (n-(Nat.fastFib s+Nat.fastFib t^2))%2=1 → 2<n-(Nat.fastFib s+Nat.fastFib t^2) →
      1<d ∧ d<n-(Nat.fastFib s+Nat.fastFib t^2) ∧ d∣n-(Nat.fastFib s+Nat.fastFib t^2) :=
    of_decide_eq_true cell
  have eqn : n-(Nat.fib s+Nat.fib t^2)=p := by omega
  simp only [Nat.fastFib_eq,eqn] at step
  have po := mod_of_odd odd
  have two := hp.two_le
  obtain ⟨big,less,divides⟩ := step hs ht (eligible.imp mod_of_odd mod_of_odd) po (by omega)
  rcases (Nat.dvd_prime hp).mp divides with h | h <;> omega


private theorem certified0 : Nat.Prime 1543 := by
  apply lucas_primality 1543 (5 : ZMod 1543)
  · change (5 : ZMod 1543) ^ 1542 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(257)) := by
      rw [show (2*(3*(257)) : Nat) = 1543-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1543) ^ 771 ≠ 1
      rw [show (5 : ZMod 1543) ^ 771 = 1542 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1543) ^ 514 ≠ 1
      rw [show (5 : ZMod 1543) ^ 514 = 861 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 257 := by norm_num
      have dv : q ∣ 257 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 1543) ^ 6 ≠ 1
      rw [show (5 : ZMod 1543) ^ 6 = 195 by reduce_mod_char] <;> decide +kernel

private theorem certified1 : Nat.Prime 2161 := by
  apply lucas_primality 2161 (23 : ZMod 2161)
  · change (23 : ZMod 2161) ^ 2160 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^4)*((3^3)*(5)) := by
      rw [show ((2^4)*((3^3)*(5)) : Nat) = 2161-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 2161) ^ 1080 ≠ 1
      rw [show (23 : ZMod 2161) ^ 1080 = 2160 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 2161) ^ 720 ≠ 1
      rw [show (23 : ZMod 2161) ^ 720 = 593 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 2161) ^ 432 ≠ 1
      rw [show (23 : ZMod 2161) ^ 432 = 953 by reduce_mod_char] <;> decide +kernel

private theorem certified2 : Nat.Prime 10711 := by
  apply lucas_primality 10711 (3 : ZMod 10711)
  · change (3 : ZMod 10711) ^ 10710 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*((3^2)*(5*(7*(17)))) := by
      rw [show (2*((3^2)*(5*(7*(17)))) : Nat) = 10711-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 10711) ^ 5355 ≠ 1
      rw [show (3 : ZMod 10711) ^ 5355 = 10710 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := hq.dvd_of_dvd_pow h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 10711) ^ 3570 ≠ 1
      rw [show (3 : ZMod 10711) ^ 3570 = 4500 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 10711) ^ 2142 ≠ 1
      rw [show (3 : ZMod 10711) ^ 2142 = 5480 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 10711) ^ 1530 ≠ 1
      rw [show (3 : ZMod 10711) ^ 1530 = 2910 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 17 := by norm_num
      have dv : q ∣ 17 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 10711) ^ 630 ≠ 1
      rw [show (3 : ZMod 10711) ^ 630 = 8950 by reduce_mod_char] <;> decide +kernel

private theorem certified3 : Nat.Prime 18773 := by
  apply lucas_primality 18773 (2 : ZMod 18773)
  · change (2 : ZMod 18773) ^ 18772 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(13*((19^2))) := by
      rw [show ((2^2)*(13*((19^2))) : Nat) = 18773-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18773) ^ 9386 ≠ 1
      rw [show (2 : ZMod 18773) ^ 9386 = 18772 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18773) ^ 1444 ≠ 1
      rw [show (2 : ZMod 18773) ^ 1444 = 15586 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 19 := by norm_num
      have dv : q ∣ 19 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 18773) ^ 988 ≠ 1
      rw [show (2 : ZMod 18773) ^ 988 = 12163 by reduce_mod_char] <;> decide +kernel

private theorem certified4 : Nat.Prime 21611 := by
  apply lucas_primality 21611 (2 : ZMod 21611)
  · change (2 : ZMod 21611) ^ 21610 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(5*(2161)) := by
      rw [show (2*(5*(2161)) : Nat) = 21611-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 21611) ^ 10805 ≠ 1
      rw [show (2 : ZMod 21611) ^ 10805 = 21610 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 21611) ^ 4322 ≠ 1
      rw [show (2 : ZMod 21611) ^ 4322 = 15961 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 2161 := certified1
      have dv : q ∣ 2161 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 21611) ^ 10 ≠ 1
      rw [show (2 : ZMod 21611) ^ 10 = 1024 by reduce_mod_char] <;> decide +kernel

private theorem certified5 : Nat.Prime 37547 := by
  apply lucas_primality 37547 (2 : ZMod 37547)
  · change (2 : ZMod 37547) ^ 37546 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(18773) := by
      rw [show (2*(18773) : Nat) = 37547-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 37547) ^ 18773 ≠ 1
      rw [show (2 : ZMod 37547) ^ 18773 = 37546 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 18773 := certified3
      have dv : q ∣ 18773 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 37547) ^ 2 ≠ 1
      rw [show (2 : ZMod 37547) ^ 2 = 4 by reduce_mod_char] <;> decide +kernel

private theorem certified6 : Nat.Prime 342373 := by
  apply lucas_primality 342373 (2 : ZMod 342373)
  · change (2 : ZMod 342373) ^ 342372 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^2)*(3*(103*(277))) := by
      rw [show ((2^2)*(3*(103*(277))) : Nat) = 342373-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 342373) ^ 171186 ≠ 1
      rw [show (2 : ZMod 342373) ^ 171186 = 342372 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 342373) ^ 114124 ≠ 1
      rw [show (2 : ZMod 342373) ^ 114124 = 97456 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 103 := by norm_num
      have dv : q ∣ 103 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 342373) ^ 3324 ≠ 1
      rw [show (2 : ZMod 342373) ^ 3324 = 215607 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 277 := by norm_num
      have dv : q ∣ 277 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 342373) ^ 1236 ≠ 1
      rw [show (2 : ZMod 342373) ^ 1236 = 56194 by reduce_mod_char] <;> decide +kernel

private theorem certified7 : Nat.Prime 528779 := by
  apply lucas_primality 528779 (2 : ZMod 528779)
  · change (2 : ZMod 528779) ^ 528778 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(419*(631)) := by
      rw [show (2*(419*(631)) : Nat) = 528779-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 528779) ^ 264389 ≠ 1
      rw [show (2 : ZMod 528779) ^ 264389 = 528778 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 419 := by norm_num
      have dv : q ∣ 419 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 528779) ^ 1262 ≠ 1
      rw [show (2 : ZMod 528779) ^ 1262 = 192391 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 631 := by norm_num
      have dv : q ∣ 631 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 528779) ^ 838 ≠ 1
      rw [show (2 : ZMod 528779) ^ 838 = 448626 by reduce_mod_char] <;> decide +kernel

private theorem certified8 : Nat.Prime 6104281 := by
  apply lucas_primality 6104281 (11 : ZMod 6104281)
  · change (11 : ZMod 6104281) ^ 6104280 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(3*(5*(7*((13^2)*(43))))) := by
      rw [show ((2^3)*(3*(5*(7*((13^2)*(43))))) : Nat) = 6104281-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 3052140 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 3052140 = 6104280 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 2034760 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 2034760 = 384451 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 1220856 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 1220856 = 680922 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 872040 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 872040 = 2508589 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := hq.dvd_of_dvd_pow h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 469560 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 469560 = 2270286 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 43 := by norm_num
      have dv : q ∣ 43 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (11 : ZMod 6104281) ^ 141960 ≠ 1
      rw [show (11 : ZMod 6104281) ^ 141960 = 1804628 by reduce_mod_char] <;> decide +kernel

private theorem certified9 : Nat.Prime 80565809 := by
  apply lucas_primality 80565809 (3 : ZMod 80565809)
  · change (3 : ZMod 80565809) ^ 80565808 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^4)*(233*(21611)) := by
      rw [show ((2^4)*(233*(21611)) : Nat) = 80565809-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 80565809) ^ 40282904 ≠ 1
      rw [show (3 : ZMod 80565809) ^ 40282904 = 80565808 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 233 := by norm_num
      have dv : q ∣ 233 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 80565809) ^ 345776 ≠ 1
      rw [show (3 : ZMod 80565809) ^ 345776 = 6680499 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 21611 := certified4
      have dv : q ∣ 21611 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 80565809) ^ 3728 ≠ 1
      rw [show (3 : ZMod 80565809) ^ 3728 = 70474741 by reduce_mod_char] <;> decide +kernel

private theorem certified10 : Nat.Prime 654890457669761 := by
  apply lucas_primality 654890457669761 (3 : ZMod 654890457669761)
  · change (3 : ZMod 654890457669761) ^ 654890457669760 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^7)*(5*(13*(977*(80565809)))) := by
      rw [show ((2^7)*(5*(13*(977*(80565809)))) : Nat) = 654890457669761-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 654890457669761) ^ 327445228834880 ≠ 1
      rw [show (3 : ZMod 654890457669761) ^ 327445228834880 = 654890457669760 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5 := by norm_num
      have dv : q ∣ 5 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 654890457669761) ^ 130978091533952 ≠ 1
      rw [show (3 : ZMod 654890457669761) ^ 130978091533952 = 72104050483363 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 13 := by norm_num
      have dv : q ∣ 13 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 654890457669761) ^ 50376189051520 ≠ 1
      rw [show (3 : ZMod 654890457669761) ^ 50376189051520 = 331274137898369 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 977 := by norm_num
      have dv : q ∣ 977 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 654890457669761) ^ 670307530880 ≠ 1
      rw [show (3 : ZMod 654890457669761) ^ 670307530880 = 566393582046371 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 80565809 := certified9
      have dv : q ∣ 80565809 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (3 : ZMod 654890457669761) ^ 8128640 ≠ 1
      rw [show (3 : ZMod 654890457669761) ^ 8128640 = 222605095427948 by reduce_mod_char] <;> decide +kernel

private theorem certified11 : Nat.Prime 19221306162423805159897 := by
  apply lucas_primality 19221306162423805159897 (5 : ZMod 19221306162423805159897)
  · change (5 : ZMod 19221306162423805159897) ^ 19221306162423805159896 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(3*(11*(10711*(37547*(342373*(528779)))))) := by
      rw [show ((2^3)*(3*(11*(10711*(37547*(342373*(528779)))))) : Nat) = 19221306162423805159897-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 9610653081211902579948 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 9610653081211902579948 = 19221306162423805159896 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 6407102054141268386632 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 6407102054141268386632 = 2833704862430480196049 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 1747391469311255014536 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 1747391469311255014536 = 17597637536617773472867 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 10711 := certified2
      have dv : q ∣ 10711 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 1794538900422351336 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 1794538900422351336 = 13505883511570493496825 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 37547 := certified5
      have dv : q ∣ 37547 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 511926549722316168 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 511926549722316168 = 2940423064446614237645 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 342373 := certified6
      have dv : q ∣ 342373 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 56141419336290552 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 56141419336290552 = 13849396115284869850492 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 528779 := certified7
      have dv : q ∣ 528779 := h6
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 19221306162423805159897) ^ 36350358396274824 ≠ 1
      rw [show (5 : ZMod 19221306162423805159897) ^ 36350358396274824 = 18756257246159294261244 by reduce_mod_char] <;> decide +kernel

private theorem certified12 : Nat.Prime 5074424826879884562212809 := by
  apply lucas_primality 5074424826879884562212809 (23 : ZMod 5074424826879884562212809)
  · change (23 : ZMod 5074424826879884562212809) ^ 5074424826879884562212808 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^3)*(3*(11*(19221306162423805159897))) := by
      rw [show ((2^3)*(3*(11*(19221306162423805159897))) : Nat) = 5074424826879884562212809-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 5074424826879884562212809) ^ 2537212413439942281106404 ≠ 1
      rw [show (23 : ZMod 5074424826879884562212809) ^ 2537212413439942281106404 = 5074424826879884562212808 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 5074424826879884562212809) ^ 1691474942293294854070936 ≠ 1
      rw [show (23 : ZMod 5074424826879884562212809) ^ 1691474942293294854070936 = 1018203526066974054998552 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 5074424826879884562212809) ^ 461311347898171323837528 ≠ 1
      rw [show (23 : ZMod 5074424826879884562212809) ^ 461311347898171323837528 = 3349275268243404749876780 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 19221306162423805159897 := certified11
      have dv : q ∣ 19221306162423805159897 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (23 : ZMod 5074424826879884562212809) ^ 264 ≠ 1
      rw [show (23 : ZMod 5074424826879884562212809) ^ 264 = 2350992181781106283443017 by reduce_mod_char] <;> decide +kernel

private theorem certified13 : Nat.Prime 250849116891980213448428000107 := by
  apply lucas_primality 250849116891980213448428000107 (2 : ZMod 250849116891980213448428000107)
  · change (2 : ZMod 250849116891980213448428000107) ^ 250849116891980213448428000106 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ 2*(3*(7*(11*(107*(5074424826879884562212809))))) := by
      rw [show (2*(3*(7*(11*(107*(5074424826879884562212809))))) : Nat) = 250849116891980213448428000107-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 125424558445990106724214000053 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 125424558445990106724214000053 = 250849116891980213448428000106 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 83616372297326737816142666702 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 83616372297326737816142666702 = 162550125542530928674569972185 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 35835588127425744778346857158 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 35835588127425744778346857158 = 911094819870286103354806974 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 22804465171998201222584363646 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 22804465171998201222584363646 = 71248585198662796990066656629 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 107 := by norm_num
      have dv : q ∣ 107 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 2344384270018506667742317758 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 2344384270018506667742317758 = 180561897939682714209844275483 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 5074424826879884562212809 := certified12
      have dv : q ∣ 5074424826879884562212809 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (2 : ZMod 250849116891980213448428000107) ^ 49434 ≠ 1
      rw [show (2 : ZMod 250849116891980213448428000107) ^ 49434 = 168435078429514417729484282648 by reduce_mod_char] <;> decide +kernel

private theorem certified14 : Nat.Prime 2553401393765018781436172050177 := by
  apply lucas_primality 2553401393765018781436172050177 (5 : ZMod 2553401393765018781436172050177)
  · change (5 : ZMod 2553401393765018781436172050177) ^ 2553401393765018781436172050176 = 1
    reduce_mod_char
  · intro q hq hd
    have hits : q ∣ (2^8)*(3*((7^2)*(11*(1543*(6104281*(654890457669761)))))) := by
      rw [show ((2^8)*(3*((7^2)*(11*(1543*(6104281*(654890457669761)))))) : Nat) = 2553401393765018781436172050177-1 by decide +kernel]
      exact hd
    simp only [hq.dvd_mul] at hits
    rcases hits with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · have f : Nat.Prime 2 := by norm_num
      have dv : q ∣ 2 := hq.dvd_of_dvd_pow h0
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 1276700696882509390718086025088 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 1276700696882509390718086025088 = 2553401393765018781436172050176 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 3 := by norm_num
      have dv : q ∣ 3 := h1
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 851133797921672927145390683392 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 851133797921672927145390683392 = 1512468039640787248268832893163 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 7 := by norm_num
      have dv : q ∣ 7 := hq.dvd_of_dvd_pow h2
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 364771627680716968776596007168 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 364771627680716968776596007168 = 1611522419783209262084037025490 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 11 := by norm_num
      have dv : q ∣ 11 := h3
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 232127399433183525585106550016 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 232127399433183525585106550016 = 192666830935027116903578609248 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 1543 := certified0
      have dv : q ∣ 1543 := h4
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 1654829159925482035927525632 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 1654829159925482035927525632 = 392619361016772026353379386373 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 6104281 := certified8
      have dv : q ∣ 6104281 := h5
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 418296830333501813143296 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 418296830333501813143296 = 828763628681409101330371850182 by reduce_mod_char] <;> decide +kernel
    · have f : Nat.Prime 654890457669761 := certified10
      have dv : q ∣ 654890457669761 := h6
      have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one
      subst q
      change (5 : ZMod 2553401393765018781436172050177) ^ 3898974803894016 ≠ 1
      rw [show (5 : ZMod 2553401393765018781436172050177) ^ 3898974803894016 = 1423385726033676714797121328263 by reduce_mod_char] <;> decide +kernel

private def divisors0 : List (List Nat) := [
  [],
  [],
  [0,0,3,0,41,3,0,3,5,0,3,3,0,3,3,0,29,3,0,3,2521,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,29,3,0,3,17,0,3,3,0,3,3,0,5,3,0,3,41,0,3,3,0,3,3,0,17,3,0,3,5,0,3,3],
  [],
  [0,0,11,0,5,61,0,5,11,0,31,11,0,5,5,0,5,5,0,11,31,0,11,5,0,61,5,0,11,11,0,11,11,0,5,61,0,5,11,0,23,11,0,5,5,0,5,5,0,11,31,0,11,5,0,61,5,0,11,11,0,11,11,0,5,61,0,5,11,0,31,11],
  [0,0,7,0,3,23,0,7,3,0,7,31,0,41,7,0,3,7,0,23,3,0,7,7,0,7,7,0,3,23,0,7,3,0,7,13,0,71,7,0,3,7,0,23,3,0,7,7,0,7,7,0,3,23,0,7,3,0,7,277,0,20641,7,0,3,7,0,23,3,0,7,7],
  [],
  [0,0,3,0,5,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,47,0,3,3,0,3,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,47,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,47,0,3,3],
  [0,0,5,0,23,379,0,281,5,0,43,5,0,23,47,0,22079,47,0,5,23,0,5,60427,0,149,24683,0,5,5,0,5,5,0,43,23,0,23,5,0,1031,5,0,59,23,0,47,47,0,5,47,0,5,5431,0,181288558639,1117,0,5,5,0,5,5,0,9634199,47,0,4363,5,0,71,5],
  [],
  [0,0,3,0,1181,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,43,0,3,3,0,3,3,0,59,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,467,0,3,3,0,3,3,0,180203053,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,43,0,3,3],
  [0,0,7,0,3,11,0,7,3,0,7,9961790837,0,1723,7,0,3,7,0,131,3,0,7,7,0,7,7,0,3,1833863,0,7,3,0,7,11,0,2657,7,0,3,7,0,773,3,0,7,7,0,7,7,0,3,37209761,0,7,3,0,7,111498335581,0,83,7,0,3,7,0,183140335139,3,0,7,7],
  [],
  [0,0,29,0,3,7,0,5,3,0,197,7,0,5,5,0,3,5,0,7,3,0,314441,5,0,897795409393,5,0,3,7,0,34252571,3,0,5,7,0,5,62853851920999,0,3,29,0,5,3,0,5,5,0,113,238865520221,0,3,5,0,29,3,0,29,7,0,7,131,0,3,113,0,5,3,0,983,29],
  [0,0,11,0,3,5,0,353,3,0,5,11,0,139,1231,0,3,97,0,11,3,0,11,87961,0,5,5431,0,3,11,0,11,3,0,1619,5,0,10973,11,0,3,11,0,757,3,0,4817,257,0,11,5,0,3,2999,0,5,3,0,11,11,0,11,11,0,3,5,0,67,3,0,5,11],
  [],
  [0,0,29,0,23,5,0,17,17,0,5,17,0,19,25819,0,29,3573103,0,293,5,0,593,19,0,5,17,0,17,17,0,19,103423,0,139,5,0,23,59876044160687,0,5,19,0,17,17,0,17,17,0,19,5,0,23,43,0,5,659,0,29,19,0,17,17,0,17,5,0,19,23,0,5,29],
  [0,0,3,0,237313,3,0,3,19,0,3,3,0,3,3,0,17,3,0,3,5,0,3,3,0,3,3,0,19,3,0,3,79,0,3,3,0,3,3,0,5,3,0,3,19,0,3,3,0,3,3,0,17,3,0,3,17,0,3,3,0,3,3,0,19,3,0,3,1619,0,3,3],
  [],
  [0,0,5,0,3,7,0,16141,3,0,19,5,0,7,23,0,3,17,0,5,3,0,5,15241,0,11,19,0,3,5,0,5,3,0,17,7,0,7,5,0,3,5,0,7,3,0,19,127,0,5,297060761,0,3,7,0,11,3,0,5,5,0,5,5,0,3,11,0,7,3,0,17,5],
  [0,0,17,0,73,47,0,11,19,0,19,47,0,11,13,0,17,11,0,17,17,0,7489,11,0,79,19,0,13,631,0,73,23,0,17,13,0,11,17,0,23,83,0,11,19,0,19,11,0,13,59,0,17,11,0,17,13,0,311,47,0,419,19,0,19,97,0,11,71,0,13,17],
  [],
  [0,0,5,0,3,11,0,13,3,0,686544559,5,0,34303,13,0,3,45013,0,5,3,0,5,3413,0,11,977,0,3,5,0,5,3,0,53,11,0,311,5,0,3,5,0,151,3,0,10051861,1693,0,5,383,0,3,841541,0,11,3,0,5,5,0,5,5,0,3,11,0,4259,3,0,13,5],
  [0,0,3,0,277,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,13,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,67867901,0,3,3,0,3,3,0,977,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,137,0,3,3],
  [],
  [0,0,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,47,0,3,3,0,3,3,0,29,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,47,0,3,3,0,3,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,47,0,3,3],
  [0,0,3,0,5,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,2203,0,3,3,0,3,3,0,193,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,2281,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,73,0,3,3],
  []]

private theorem prime0 : Nat.Prime 250849116891980213448428000107 := certified13

theorem least_ordinary_0 :
    (Nat.Prime 250849116891980213448428000107 ∧ Odd 250849116891980213448428000107 ∧ Odd (Nat.fib 28) ∧
      250849116891980213448428000107 + Nat.fib 28 + Nat.fib 7^2 = 250849116891980213448428318087) ∧
    ∀ p s t : Nat, p.Prime → Odd p → 1<s → 1<t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
      p+Nat.fib s+Nat.fib t^2=250849116891980213448428318087 → 28≤s := by
  constructor
  · exact ⟨prime0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro p s t hp ho hs ht eligible sum
    exact lower_bound (T := 73) divisors0 (by decide +kernel) (by decide +kernel) hp ho hs ht eligible sum

private def divisors1 : List (List Nat) := [
  [],
  [],
  [0,0,3,0,41,3,0,3,5,0,3,3,0,3,3,0,13,3,0,3,1997,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,13,3,0,3,13,0,3,3,0,3,3,0,5,3,0,3,41,0,3,3,0,3,3,0,17,3,0,3,5,0,3,3,0,3,3],
  [],
  [0,0,11,0,5,13,0,5,11,0,31,11,0,5,5,0,5,5,0,11,13,0,11,5,0,61,5,0,11,11,0,11,11,0,5,61,0,5,11,0,23,11,0,5,5,0,5,5,0,11,13,0,11,5,0,61,5,0,11,11,0,11,11,0,5,13,0,5,11,0,31,11,0,5,5],
  [0,0,7,0,3,23,0,7,3,0,7,31,0,41,7,0,3,7,0,19,3,0,7,7,0,7,7,0,3,23,0,7,3,0,7,19,0,19,7,0,3,7,0,23,3,0,7,7,0,7,7,0,3,19,0,7,3,0,7,20641,0,20641,7,0,3,7,0,23,3,0,7,7,0,7,7],
  [],
  [0,0,3,0,5,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,47,0,3,3,0,3,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,47,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,47,0,3,3,0,3,3],
  [0,0,5,0,23,23342801,0,59,5,0,19,5,0,23,47,0,409,37,0,5,23,0,5,331,0,509,19,0,5,5,0,5,5,0,47,23,0,23,5,0,209623133,5,0,131,19,0,19,47,0,5,47,0,5,69031289,0,37,37,0,5,5,0,5,5,0,19,47,0,311,5,0,32233,5,0,687953008096381,3015763],
  [],
  [0,0,3,0,351653328619,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,13,0,3,3,0,3,3,0,171299510441767,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,859,0,3,3,0,3,3,0,95131,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,157,0,3,3,0,3,3],
  [0,0,7,0,3,11,0,7,3,0,7,13,0,379,7,0,3,7,0,5209,3,0,7,7,0,7,7,0,3,2214506748073,0,7,3,0,7,11,0,43,7,0,3,7,0,401,3,0,7,7,0,7,7,0,3,13,0,7,3,0,7,13,0,127,7,0,3,7,0,13,3,0,7,7,0,7,7],
  [],
  [0,0,19,0,3,7,0,5,3,0,59,7,0,5,5,0,3,5,0,7,3,0,43,5,0,79,5,0,3,7,0,113,3,0,5,7,0,5,19,0,3,59,0,5,3,0,5,5,0,43,72167,0,3,5,0,19,3,0,312320361329,7,0,7,101,0,3,6733,0,5,3,0,19,19,0,5,5],
  [0,0,11,0,3,5,0,193,3,0,5,11,0,6907,19,0,3,5851,0,11,3,0,11,1009,0,5,99163544409173,0,3,11,0,11,3,0,107,5,0,107,11,0,3,11,0,113,3,0,673032716771,493314567203,0,11,5,0,3,419,0,5,3,0,11,11,0,11,11,0,3,5,0,7361701,3,0,5,11,0,107,67],
  [],
  [0,0,345708569,0,23,5,0,17,17,0,5,17,0,23,107,0,211,227,0,73,5,0,89,467,0,5,17,0,17,17,0,101,40000619173,0,1621,5,0,23,7847243,0,5,9521,0,17,17,0,17,17,0,139,5,0,23,449,0,5,911,0,107,23,0,17,17,0,17,5,0,140505161,23,0,5,191,0,127,29021],
  [0,0,3,0,59,3,0,3,29,0,3,3,0,3,3,0,17,3,0,3,5,0,3,3,0,3,3,0,2203,3,0,3,32803,0,3,3,0,3,3,0,5,3,0,3,3996017,0,3,3,0,3,3,0,17,3,0,3,17,0,3,3,0,3,3,0,29,3,0,3,587,0,3,3,0,3,3],
  [],
  [0,0,5,0,3,7,0,149,3,0,23,5,0,7,23,0,3,17,0,5,3,0,5,101,0,11,23339,0,3,5,0,5,3,0,17,7,0,7,5,0,3,5,0,7,3,0,31,634651,0,5,57329,0,3,7,0,11,3,0,5,5,0,5,5,0,3,11,0,7,3,0,17,5,0,17,17],
  [0,0,17,0,3391,47,0,11,23,0,311,47,0,11,29,0,17,11,0,17,17,0,107,11,0,157,757,0,29,20483,0,173,23,0,17,17,0,11,17,0,23,17713904434453,0,11,101,0,722963,11,0,17899619,107,0,17,11,0,17,17,0,107,47,0,259499,100213,0,23,8417644607,0,11,2719,0,17,17,0,11,17],
  [],
  [0,0,5,0,3,11,0,239,3,0,127,5,0,66373,103843,0,3,114199,0,5,3,0,5,151,0,11,17166239,0,3,5,0,5,3,0,107,11,0,107,5,0,3,5,0,229,3,0,167,1459,0,5,193,0,3,1663,0,11,3,0,5,5,0,5,5,0,3,11,0,307,3,0,107,5,0,107,107],
  [0,0,3,0,79,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,126337,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,149,0,3,3,0,3,3,0,19,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,43,0,3,3,0,3,3],
  [],
  [0,0,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,29,0,3,3,0,3,3,0,13,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,47,0,3,3,0,3,3,0,47,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,47,0,3,3,0,3,3],
  [0,0,3,0,5,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,131,0,3,3,0,3,3,0,19,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,29,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,953,0,3,3,0,3,3],
  []]

private theorem prime1 : Nat.Prime 2553401393765018781436172050177 := certified14

theorem least_ordinary_1 :
    (Nat.Prime 2553401393765018781436172050177 ∧ Odd 2553401393765018781436172050177 ∧ Odd (Nat.fib 28) ∧
      2553401393765018781436172050177 + Nat.fib 28 + Nat.fib 23^2 = 2553401393765018781436993591637) ∧
    ∀ p s t : Nat, p.Prime → Odd p → 1<s → 1<t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
      p+Nat.fib s+Nat.fib t^2=2553401393765018781436993591637 → 28≤s := by
  constructor
  · exact ⟨prime1, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro p s t hp ho hs ht eligible sum
    exact lower_bound (T := 75) divisors1 (by decide +kernel) (by decide +kernel) hp ho hs ht eligible sum

end A154258.RareInputs
#print axioms A154258.RareInputs.lower_bound
#print axioms A154258.RareInputs.least_ordinary_0
#print axioms A154258.RareInputs.least_ordinary_1
