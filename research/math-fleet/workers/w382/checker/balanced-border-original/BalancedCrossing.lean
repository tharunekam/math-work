import Orientation
import Extrema

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval FourTermInterval.Extrema

/-- The left word is read from site zero and the right word from site 89. -/
def crossing (l r a d : Nat) : Bool :=
  decide (0 < d ∧ a+d < 45 ∧ 45 ≤ a+2*d ∧ a+3*d < 90) &&
    l.testBit a && l.testBit (a+d) && r.testBit (89-(a+2*d)) && r.testBit (89-(a+3*d))

private theorem left_bit {s : Nat → Bool} {l : Nat} (fixed : mask s 0 45 = l)
    (i : Nat) (range : i < 45) : l.testBit i = s i := by
  simpa only [fixed,Nat.zero_add] using mask_testBit s 0 45 i range

private theorem right_bit {s : Nat → Bool} {r : Nat}
    (fixed : mask (Orientation.reflect 90 s) 0 45 = r)
    (j : Nat) (lo : 45 ≤ j) (hi : j < 90) : r.testBit (89-j) = s j := by
  have h := left_bit fixed (89-j) (by omega)
  simpa only [Orientation.reflect,show 90-1-(89-j) = j by omega] using h

theorem impossible {s : Nat → Bool} {l r a d : Nat} (free : Free s 90)
    (left : mask s 0 45 = l) (right : mask (Orientation.reflect 90 s) 0 45 = r)
    (record : crossing l r a d = true) : False := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq] at record
  obtain ⟨⟨⟨⟨⟨pos,low,high,last⟩,first⟩,second⟩,third⟩,fourth⟩ := record
  exact free a d pos last
    ((left_bit left a (by omega)).symm.trans first)
    ((left_bit left (a+d) low).symm.trans second)
    ((right_bit right (a+2*d) high (by omega)).symm.trans third)
    ((right_bit right (a+3*d) (by omega) last).symm.trans fourth)

/-- Three occupied terms in the left half force the fourth site in the right half to be empty. -/
theorem forced_omission {s : Nat → Bool} {l r : Nat} (free : Free s 90)
    (left : mask s 0 45 = l) (right : mask (Orientation.reflect 90 s) 0 45 = r)
    {a d : Nat} (positive : 0 < d) (third : a+2*d < 45) (crosses : 45 ≤ a+3*d)
    (p : l.testBit a = true) (q : l.testBit (a+d) = true) (v : l.testBit (a+2*d) = true) :
    r.testBit (89-(a+3*d)) = false := by
  have room : a+3*d < 90 := by omega
  cases last : r.testBit (89-(a+3*d)) with
  | false => rfl
  | true =>
    exact False.elim (free a d positive room
      ((left_bit left a (by omega)).symm.trans p)
      ((left_bit left (a+d) (by omega)).symm.trans q)
      ((left_bit left (a+2*d) third).symm.trans v)
      ((right_bit right (a+3*d) crosses room).symm.trans last))

structure Witness where
  left : Nat
  right : Nat
  start : Nat
  step : Nat

def Witness.valid (w : Witness) := crossing w.left w.right w.start w.step

theorem rejects {rows : List Witness} (verified : rows.all Witness.valid = true)
    {w : Witness} (member : w ∈ rows) {s : Nat → Bool} (free : Free s 90)
    (left : mask s 0 45 = w.left) (right : mask (Orientation.reflect 90 s) 0 45 = w.right) : False :=
  impossible free left right (List.all_eq_true.mp verified w member)

#print axioms impossible
#print axioms forced_omission
#print axioms rejects
end Erdos142Interval90.BalancedCrossing
