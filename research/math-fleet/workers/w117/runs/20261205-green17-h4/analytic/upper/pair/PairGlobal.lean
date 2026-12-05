import FastPair
import UpperRollup

/-! A 46-cell red cap from two 23-cell windows, with the order handled by reflection. -/

namespace Green17Upper.Pair

def rev (f : Nat → Bool) (i : Nat) := f (45-i)

theorem shift {f : Nat → Bool} {w} (free : NoAP f w) (s n : Nat) (lim : s+n ≤ w) :
    NoAP (fun j => f (s+j)) n := by
  intro a d dp inside l m h
  apply free (s+a) d dp (by omega) l
  · simpa [Nat.add_assoc] using m
  · simpa [Nat.add_assoc] using h

theorem reverse_free {f : Nat → Bool} (free : NoAP f 46) : NoAP (rev f) 46 := by
  intro a d dp lim ra rb rc
  apply free (45-(a+2*d)) d dp (by omega) rc
  · rwa [show 45-(a+2*d)+d=45-(a+d) by omega]
  · rwa [show 45-(a+2*d)+2*d=45-a by omega]

theorem reverse_tally (f : Nat → Bool) (i n : Nat) (inside : i+n ≤ 46) :
    tally (rev f) i n = tally f (46-(i+n)) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (if f (45-i) then 1 else 0) + tally (rev f) (i+1) n = tally f (46-(i+(n+1))) (n+1)
    have step := join_tally f (46-(i+(n+1))) n 1
    rw [ih _ (by omega),step]
    rw [show 46-(i+1+n)=46-(i+(n+1)) by omega,
        show 46-(i+(n+1))+n=45-i by omega]
    simp [tally,Nat.add_comm]

theorem sixteen_in_46 (checked : Fast.front 8 23 0 0 9 = false) (nine : ShortBound) (f : Nat → Bool) (free : NoAP f 46) :
    tally f 0 46 ≤ 16 := by
  have band (s : Nat) (hs : s+23≤46) : tally f s 23 ≤ 9 := by
    have q := nine _ (shift free s 23 hs)
    rwa [shift_tally,Nat.add_zero] at q
  have a := band 0 (by decide)
  have b := band 23 (by decide)
  have s : tally f 0 46=tally f 0 23+tally f 23 23 := join_tally f 0 23 23
  apply Classical.byContradiction
  intro many
  by_cases left : 9 ≤ tally f 0 23
  · exact Fast.eliminates_pair free checked left (by omega)
  · apply Fast.eliminates_pair (reverse_free free) checked
    · have t : tally (rev f) 0 23=tally f 23 23 := reverse_tally f 0 23 (by decide)
      omega
    · have t : tally (rev f) 23 23=tally f 0 23 := reverse_tally f 23 23 (by decide)
      omega

theorem upper96 (checked : Fast.front 8 23 0 0 9 = false) (nine : ShortBound) (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 96 := by
  have center : NoAP (color r) 278 := by
    intro a d dp lim ra rb rc
    apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change color r (a+t.val*d) = true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h] using ra
    · simpa [h] using rb
    · simpa [h] using rc
  have one (s : Nat) (lim : s+46 ≤ 278) : tally (color r) s 46 ≤ 16 := by
    have t := sixteen_in_46 checked nine _ (shift center s 46 lim)
    rwa [shift_tally,Nat.add_zero] at t
  have blocks (k : Nat) (hk : k ≤ 6) : tally (color r) 0 (46*k) ≤ 16*k := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.mul_succ,join_tally]
      have l := ih (by omega)
      have r := one (46*k) (by omega)
      simp only [Nat.zero_add];omega
  have base : tally (color r) 0 276 ≤ 96 := blocks 6 (by decide)
  have sum : tally (color r) 0 278=tally (color r) 0 276+tally (color r) 276 2 :=
    join_tally (color r) 0 276 2
  have empty : tally (color r) 276 2 = 0 := by
    change (if r (Fin.ofNat 278 276) then 1 else 0) +
      ((if r (Fin.ofNat 278 277) then 1 else 0) + 0) = 0
    rw [last,penult]
    decide
  omega

#print axioms upper96
end Green17Upper.Pair
