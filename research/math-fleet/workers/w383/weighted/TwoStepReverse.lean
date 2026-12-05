import TwoStepTransfer

namespace TwoStepReverse
open TwoStepTransfer

def charge (b c : Bool) : Nat := white b + bit c

theorem local_bound (a b c d : Bool) :
    charge (rule a b c) (rule b c d) + white a ≤ charge b c + 2*white c := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bound (b c : Bool) : charge b c ≤ 2 := by
  cases b <;> cases c <;> decide

def value (r : Int → Bool) (i : Int) : Nat := charge (r (i+1)) (r (i+2))

theorem step (x : Nat → Int → Bool)
    (h : ∀ t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1))) (t : Nat) (i : Int) :
    value (x (t+1)) i + white (x t i) ≤ value (x t) i + 2*white (x t (i+2)) := by
  unfold value
  rw [h t (i+1),h t (i+2)]
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,
    show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  exact local_bound _ _ _ _

theorem telescope (x : Nat → Int → Bool)
    (h : ∀ t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
    (n : Nat) (i : Int) : value (x n) i + count white x i n ≤
      value (x 0) i + 2*count white x (i+2) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have hs := step x h n i
    simp only [count]
    omega

theorem reverse_two_site_transfer (x : Nat → Int → Bool)
    (h : ∀ t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
    (n : Nat) (i : Int) : count white x i n ≤ 2*count white x (i+2) n + 2 := by
  have ht := telescope x h n i
  have hb : value (x 0) i ≤ 2 := bound _ _
  omega

end TwoStepReverse
#print axioms TwoStepReverse.local_bound
#print axioms TwoStepReverse.telescope
#print axioms TwoStepReverse.reverse_two_site_transfer

