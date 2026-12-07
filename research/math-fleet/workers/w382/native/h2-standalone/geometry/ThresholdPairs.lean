import Std

namespace Erdos142Interval90.ThresholdPairs

/-- A threshold chosen inside the unresolved interval of the selected side. -/
def pivot (target low high otherLow otherHigh : Nat) : Nat :=
  max low (min (high-1) (target-(otherLow+otherHigh)/2))

/-- Only a positive side certificate tightens an upper bound. The lower endpoints guide the search. -/
def check (target : Nat) (left right : Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, a, _, b => decide (a+b ≤ target)
  | n+1, al, a, bl, b =>
    if a+b ≤ target then true
    else if target < al+bl then false
    else if b-bl ≤ a-al then
      let k := pivot target al a bl b
      if left k then check target left right n al k bl b
      else check target left right n (k+1) a bl b
    else
      let k := pivot target bl b al a
      if right k then check target left right n al a bl k
      else check target left right n al a (k+1) b

theorem sound (target x y : Nat) (left right : Nat → Bool)
    (leftSound : ∀ k, left k = true → x ≤ k)
    (rightSound : ∀ k, right k = true → y ≤ k)
    (fuel al a bl b : Nat) (aBound : x ≤ a) (bBound : y ≤ b)
    (accepted : check target left right fuel al a bl b = true) : x+y ≤ target := by
  induction fuel generalizing al a bl b with
  | zero =>
    have limit : a+b ≤ target := of_decide_eq_true accepted
    omega
  | succ n ih =>
    by_cases done : a+b ≤ target
    · omega
    · by_cases reject : target < al+bl
      · simp [check,done,reject] at accepted
      · by_cases takeLeft : b-bl ≤ a-al
        · let k := pivot target al a bl b
          simp only [check,if_neg done,if_neg reject,if_pos takeLeft] at accepted
          change (if left k then check target left right n al k bl b
                  else check target left right n (k+1) a bl b) = true at accepted
          cases hit : left k with
          | false => exact ih (k+1) a bl b aBound bBound (by simpa [hit] using accepted)
          | true => exact ih al k bl b (leftSound k hit) bBound (by simpa [hit] using accepted)
        · let k := pivot target bl b al a
          simp only [check,if_neg done,if_neg reject,if_neg takeLeft] at accepted
          change (if right k then check target left right n al a bl k
                  else check target left right n al a (k+1) b) = true at accepted
          cases hit : right k with
          | false => exact ih al a (k+1) b aBound bBound (by simpa [hit] using accepted)
          | true => exact ih al a bl k aBound (rightSound k hit) (by simpa [hit] using accepted)

/-- Try to save one point from one of the two available upper certificates. -/
def oneGap (target a b : Nat) (left right : Nat → Bool) : Bool :=
  decide (a+b ≤ target) ||
    (decide (a+b = target+1) &&
      ((decide (0<a) && left (a-1)) || (decide (0<b) && right (b-1))))

theorem oneGap_sound (target x y a b : Nat) (left right : Nat → Bool)
    (lx : x ≤ a) (ry : y ≤ b) (leftSound : ∀ k, left k = true → x ≤ k)
    (rightSound : ∀ k, right k = true → y ≤ k) (yes : oneGap target a b left right = true) :
    x+y ≤ target := by
  simp only [oneGap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  rcases yes with total | ⟨total,⟨positive,cert⟩|⟨positive,cert⟩⟩
  · omega
  · have := leftSound _ cert
    omega
  · have := rightSound _ cert
    omega

#print axioms oneGap_sound

#print axioms sound
end Erdos142Interval90.ThresholdPairs
