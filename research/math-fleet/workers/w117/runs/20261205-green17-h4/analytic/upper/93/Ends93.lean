import Triple92

/-! The red endpoints of a saturated 93-cell interval force blue midpoint positions
between the larger half and the right endpoint. -/
namespace Green17Upper.Ends93
open Quota92 Segments

def mids (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mids l n ||| (if l.testBit (46-2*n) then 2^n else 0)

theorem midpoint_bit {l n j : Nat} (h : (mids l n).testBit j=true) :
    j<n ∧ l.testBit (46-2*j)=true := by
  induction n with
  | zero => simp [mids] at h
  | succ n ih =>
    rw [mids,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with earlier|current
    · obtain ⟨lt,m⟩ := ih earlier
      exact ⟨by omega,m⟩
    · cases seen : l.testBit (46-2*n) with
      | false => simp [seen] at current
      | true =>
        simp only [seen,if_true,Nat.testBit_two_pow,decide_eq_true_eq] at current
        subst j
        exact ⟨by omega,seen⟩

theorem block_midpoints {f : Nat → Bool} (free : NoAP f 93) (last : f 92=true)
    {l b : Nat} (previous : Behind f 46 l) (banned : Blocked f 93 46 b) :
    Blocked f 93 46 (b ||| mids l 23) := by
  intro j fit bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with old|extra
  · exact banned j fit old
  · obtain ⟨small,sel⟩ := midpoint_bit extra
    obtain ⟨_,_,leftRed⟩ := previous _ sel
    have src : f (2*j)=true := by simpa only [show 46-(46-2*j)=2*j by omega] using leftRed
    cases here : f (46+j) with
    | false => rfl
    | true =>
      apply False.elim
      exact free (2*j) (46-j) (by omega) (by omega) src
        (by simpa only [show 2*j+(46-j)=46+j by omega] using here)
        (by simpa only [show 2*j+2*(46-j)=92 by omega] using last)

def rightWalk (right l b : Nat) : Bool :=
  walk (program [(1,1)]) 46 l (b ||| mids l 23) (right-1)

def halves (left right : Nat) := walk (rightWalk right) 45 2 0 (left-1)

theorem forced_complete (f : Nat → Bool) (free : NoAP f 93) (left right : Nat)
    (first : f 0=true) (last : f 92=true) (lcap : left≤tally f 0 46)
    (rcap : right≤tally f 47 46) : halves left right=true := by
  have redL : left-1≤tally f 1 45 := by
    change left≤(if f 0 then 1 else 0)+tally f 1 45 at lcap
    rw [first] at lcap
    change left≤1+tally f 1 45 at lcap
    omega
  have endjoin := join_tally f 47 45 1
  have rightLast : tally f (47+45) 1=1 := by simp [tally,last]
  rw [rightLast] at endjoin
  change tally f 47 46=tally f 47 45+1 at endjoin
  have midjoin : tally f 46 46=tally f 46 1+tally f 47 45 := join_tally f 46 1 45
  have redR : right-1≤tally f 46 46 := by omega
  have prev : Behind f 1 2 := by
    intro j h
    change (2^1 : Nat).testBit j=true at h
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst j
    exact ⟨by decide,by decide,first⟩
  apply walk_complete free (rightWalk right) 45 1 2 0 (left-1) (by decide) prev
    (by intro j _ h; simp at h) redL
  intro l b lgood bgood
  apply walk_complete free (program [(1,1)]) 46 46 l (b ||| mids l 23) (right-1) (by decide)
    lgood (block_midpoints free last lgood bgood) redR
  intro u v xgood ygood
  have lastCount : 1≤tally f 92 1 := by simp [tally,last]
  apply walk_complete free (program []) 1 92 u v 1 (by decide) xgood ygood lastCount
  intro _ _ _ _
  rfl

theorem fork {next : Nat → Nat → Bool} (n l b k : Nat)
    (no : walk next n (l<<<1) (b>>>1) (k+1)=false)
    (yes : walk next n ((l<<<1)|||2) ((b|||l)>>>1) k=false) :
    walk next (n+1) l b (k+1)=false := by
  rw [walk]; simp [no,yes]

theorem locked {next : Nat → Nat → Bool} (n l b k : Nat) (bit : b.testBit 0=true)
    (no : walk next n (l<<<1) (b>>>1) (k+1)=false) :
    walk next (n+1) l b (k+1)=false := by
  rw [walk]; simp [no,bit]

#print axioms block_midpoints
#print axioms forced_complete
end Green17Upper.Ends93
