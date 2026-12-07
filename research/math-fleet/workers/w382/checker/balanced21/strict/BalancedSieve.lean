import BalancedCrossing

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval FourTermInterval.Extrema

/-- A three-term prefix in the left half whose next term is site 45+j. -/
def forbids (l j : Nat) : Bool :=
  (List.range 22).any fun k =>
    let d := k+1
    let last := 45+j
    decide (3*d ≤ last ∧ last-d < 45) &&
      l.testBit (last-3*d) && l.testBit (last-2*d) && l.testBit (last-d)

/-- Occupied sites on the facing side avoid all forced omissions. -/
def compatible (l r : Nat) : Bool :=
  (List.range 22).all fun j => !(forbids l j && r.testBit (44-j))

theorem forward {s : Nat → Bool} {l r : Nat} (free : Free s 90)
    (left : mask s 0 45 = l) (right : mask (Orientation.reflect 90 s) 0 45 = r) :
    compatible l r = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have small := List.mem_range.mp hj
  cases banned : forbids l j with
  | false => simp only [Bool.false_and,Bool.not_false]
  | true =>
    unfold forbids at banned
    obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp banned
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨⟨⟨⟨origin,inside⟩,first⟩,second⟩,third⟩ := hit
    let a := 45+j-3*(k+1)
    have mid : a+(k+1) = 45+j-2*(k+1) := by dsimp [a]; omega
    have endp : a+2*(k+1) = 45+j-(k+1) := by dsimp [a]; omega
    have last : a+3*(k+1) = 45+j := by dsimp [a]; omega
    have off := forced_omission (a:=a) (d:=k+1) free left right (by omega)
      (by omega) (by omega) first (mid ▸ second) (endp ▸ third)
    rw [last, show 89-(45+j) = 44-j by omega] at off
    simp only [off,Bool.and_false,Bool.not_false]

private theorem masks_agree (f g : Nat → Bool) (i n : Nat)
    (agree : ∀ j, i ≤ j → j < i+n → f j = g j) : mask f i n = mask g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have start := agree i (by omega) (by omega)
    have tail := ih (i+1) (fun j lo hi => agree j (by omega) (by omega))
    simp only [mask,start,tail]

theorem both {s : Nat → Bool} {l r : Nat} (free : Free s 90)
    (left : mask s 0 45 = l) (right : mask (Orientation.reflect 90 s) 0 45 = r) :
    compatible l r = true ∧ compatible r l = true := by
  refine ⟨forward free left right, ?_⟩
  apply forward (Orientation.free_reflect free) right
  refine Eq.trans (masks_agree _ s 0 45 ?_) left
  intro j _ inside
  simp only [Orientation.reflect,show 90-1-(90-1-j) = j by omega]

#print axioms forward
#print axioms both
end Erdos142Interval90.BalancedCrossing
