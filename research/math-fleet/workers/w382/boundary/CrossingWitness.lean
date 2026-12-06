import Orientation
import Extrema

namespace Erdos142Interval90.CrossingWitness
open FourTermInterval FourTermInterval.Extrema

def occupied (left right i : Nat) : Bool :=
  if i < 45 then left.testBit i else right.testBit (89-i)

theorem occupied_eq (s : Nat → Bool) (i : Nat) (inside : i < 90) :
    occupied (mask s 0 45) (mask (Orientation.reflect 90 s) 0 45) i = s i := by
  by_cases front : i < 45
  · simp only [occupied, if_pos front, mask_testBit _ _ _ _ front, Nat.zero_add]
  · have back : 89-i < 45 := by omega
    simp only [occupied, if_neg front, mask_testBit _ _ _ _ back, Nat.zero_add,
      Orientation.reflect, show 90-1-(89-i)=i by omega]

structure Witness where
  left : Nat
  right : Nat
  first : Nat
  step : Nat

def Witness.valid (r : Witness) : Bool :=
  decide (0 < r.step ∧ r.first+3*r.step < 90) &&
    (occupied r.left r.right r.first &&
      (occupied r.left r.right (r.first+r.step) &&
        (occupied r.left r.right (r.first+2*r.step) && occupied r.left r.right (r.first+3*r.step))))

theorem Witness.excludes (r : Witness) (checked : r.valid = true)
    {s : Nat → Bool} (free : Free s 90)
    (front : mask s 0 45 = r.left)
    (back : mask (Orientation.reflect 90 s) 0 45 = r.right) : False := by
  simp only [Witness.valid, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨positive, inside⟩, h0, h1, h2, h3⟩ := checked
  have choose (i : Nat) (fits : i < 90) (on : occupied r.left r.right i = true) : s i = true := by
    rw [←front, ←back, occupied_eq s i fits] at on
    exact on
  exact free r.first r.step positive inside (choose _ (by omega) h0) (choose _ (by omega) h1)
    (choose _ (by omega) h2) (choose _ inside h3)

theorem excludes_of_list {rows : List Witness} (checked : rows.all Witness.valid = true)
    {r : Witness} (listed : r ∈ rows) {s : Nat → Bool} (free : Free s 90)
    (front : mask s 0 45 = r.left) (back : mask (Orientation.reflect 90 s) 0 45 = r.right) : False :=
  r.excludes (List.all_eq_true.mp checked _ listed) free front back

end Erdos142Interval90.CrossingWitness
