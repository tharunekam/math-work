import TwoStepTransfer

namespace TwoStepBlackForward
open TwoStepTransfer
def phi (b c d e f g : Bool) : Nat := (#[4,1,6,1,2,0,6,3,6,2,4,5,2,0,2,4,4,3,3,1,2,0,2,4,4,4,6,3,6,0,2,2,4,1,5,1,2,0,4,5,4,2,4,3,4,0,2,2,4,3,3,1,2,0,2,4,2,4,6,3,6,0,2,2] : Array Nat).getD (bit b+2*(bit c+2*(bit d+2*(bit e+2*(bit f+2*(bit g)))))) 0
theorem localBound : ∀ a b c d e f g h : Bool,
  phi (rule a b c) (rule b c d) (rule c d e) (rule d e f) (rule e f g) (rule f g h) + bit c ≤ phi b c d e f g + 6*bit a := by decide
theorem cap : ∀ b c d e f g : Bool, phi b c d e f g ≤ 6 := by decide
def value (f : Int → Bool) (i : Int) : Nat := phi (f (i+1)) (f (i+2)) (f (i+3)) (f (i+4)) (f (i+5)) (f (i+6))
theorem step (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (i : Int) : value (x (t+1)) i + bit (x t (i+2)) ≤ value (x t) i + 6*bit (x t i) := by
  unfold value
  simp only [h,show (i+1)-1 = i by omega,
    show (i+1)+1 = i+2 by omega,
    show (i+2)-1 = i+1 by omega,
    show (i+2)+1 = i+3 by omega,
    show (i+3)-1 = i+2 by omega,
    show (i+3)+1 = i+4 by omega,
    show (i+4)-1 = i+3 by omega,
    show (i+4)+1 = i+5 by omega,
    show (i+5)-1 = i+4 by omega,
    show (i+5)+1 = i+6 by omega,
    show (i+6)-1 = i+5 by omega,
    show (i+6)+1 = i+7 by omega]
  exact localBound _ _ _ _ _ _ _ _
theorem telescope (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : value (x n) i + count bit x (i+2) n ≤ value (x 0) i + 6*count bit x i n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e := step x h n i
    simp only [count]
    omega
theorem bound (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : count bit x (i+2) n ≤ 6*count bit x i n + 6 := by
  have e := telescope x h n i
  have b : value (x 0) i ≤ 6 := cap _ _ _ _ _ _
  omega
end TwoStepBlackForward
#print axioms TwoStepBlackForward.localBound
#print axioms TwoStepBlackForward.bound

namespace TwoStepBlackReverse
open TwoStepTransfer
def phi (b c d : Bool) : Nat := (#[3,1,0,0,1,2,0,0] : Array Nat).getD (bit b+2*(bit c+2*(bit d))) 0
theorem localBound : ∀ a b c d e : Bool,
  phi (rule a b c) (rule b c d) (rule c d e) + bit a ≤ phi b c d + 4*bit c := by decide
theorem cap : ∀ b c d : Bool, phi b c d ≤ 3 := by decide
def value (f : Int → Bool) (i : Int) : Nat := phi (f (i+1)) (f (i+2)) (f (i+3))
theorem step (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (i : Int) : value (x (t+1)) i + bit (x t i) ≤ value (x t) i + 4*bit (x t (i+2)) := by
  unfold value
  simp only [h,show (i+1)-1 = i by omega,
    show (i+1)+1 = i+2 by omega,
    show (i+2)-1 = i+1 by omega,
    show (i+2)+1 = i+3 by omega,
    show (i+3)-1 = i+2 by omega,
    show (i+3)+1 = i+4 by omega]
  exact localBound _ _ _ _ _
theorem telescope (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : value (x n) i + count bit x i n ≤ value (x 0) i + 4*count bit x (i+2) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e := step x h n i
    simp only [count]
    omega
theorem bound (x : Nat → Int → Bool)
    (h : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : count bit x i n ≤ 4*count bit x (i+2) n + 3 := by
  have e := telescope x h n i
  have b : value (x 0) i ≤ 3 := cap _ _ _
  omega
end TwoStepBlackReverse
#print axioms TwoStepBlackReverse.localBound
#print axioms TwoStepBlackReverse.bound
