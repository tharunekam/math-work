import Mathlib.Data.Nat.Fib.Basic

namespace SunA154258.Quartet

private abbrev F := Nat.fib

theorem square_split (r : ℕ) :
    F (2*r+8) + F (r+3)^2 = F (r+5)^2 := by
  have sum := Nat.fib_add (r+3) (r+4)
  have eq : r+3+(r+4)+1 = 2*r+8 := by omega
  rw [eq] at sum
  have recurrence : F (r+5) = F (r+3)+F (r+4) := Nat.fib_add_two
  change F (2*r+8) = F (r+3)*F (r+4) + F (r+4)*F (r+5) at sum
  rw [sum,recurrence]
  ring

theorem lower_gap (r : ℕ) :
    F (2*r+7) + F (r+4)^2 + F (r+4)*F (r+1) = F (r+5)^2 := by
  have dupl := Nat.fib_two_mul_add_one (r+3)
  have eq : 2*(r+3)+1 = 2*r+7 := by omega
  rw [eq] at dupl
  change F (2*r+7) = F (r+4)^2 + F (r+3)^2 at dupl
  have r5 : F (r+5) = F (r+3)+F (r+4) := Nat.fib_add_two
  have r4 : F (r+4) = F (r+2)+F (r+3) := Nat.fib_add_two
  have r3 : F (r+3) = F (r+1)+F (r+2) := Nat.fib_add_two
  rw [dupl,r5,r4,r3]
  ring

theorem below_square {r s t : ℕ} (hs : s ≤ 2*r+7) (ht : t ≤ r+4) :
    F s + F t^2 < F (r+5)^2 := by
  have pos := Nat.mul_pos (Nat.fib_pos.mpr (by omega : 0 < r+4))
      (Nat.fib_pos.mpr (by omega : 0 < r+1))
  have le := Nat.add_le_add (Nat.fib_mono hs) (Nat.pow_le_pow_left (Nat.fib_mono ht) 2)
  have gap := lower_gap r
  change 0 < F (r+4)*F (r+1) at pos
  change F s + F t^2 ≤ F (2*r+7) + F (r+4)^2 at le
  omega

theorem square_excludes_short_linear {r s t : ℕ} (hs : s ≤ 2*r+7) (hpos : 1 < s) :
    F s + F t^2 ≠ F (r+5)^2 := by
  by_cases ht : t ≤ r+4
  · exact Nat.ne_of_lt (below_square hs ht)
  · have sq := Nat.pow_le_pow_left (Nat.fib_mono (show r+5 ≤ t by omega)) 2
    have pos := Nat.fib_pos.mpr (by omega : 0 < s)
    change F (r+5)^2 ≤ F t^2 at sq
    change 0 < F s at pos
    omega

theorem fib_three (r : ℕ) : F (r+3)%2 = F r%2 := by
  have a : F (r+2) = F r + F (r+1) := Nat.fib_add_two
  have b : F (r+3) = F (r+1) + F (r+2) := Nat.fib_add_two
  omega

theorem fib_parity : (n : ℕ) → F n % 2 = (if n % 3 = 0 then 0 else 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by
    rw [fib_three, fib_parity n, show (n+3)%3=n%3 by omega]

end SunA154258.Quartet
