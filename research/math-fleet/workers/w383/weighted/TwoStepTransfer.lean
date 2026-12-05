import Std.Tactic

namespace TwoStepTransfer

def bit (b : Bool) : Nat := if b then 1 else 0
def white (b : Bool) : Nat := if b then 0 else 1
def pack (b c d e f : Bool) : Nat := bit b + 2*(bit c + 2*(bit d + 2*(bit e + 2*bit f)))
def phi (b c d e f : Bool) : Nat :=
  (#[2,1,0,3,3,7,0,5,5,1,0,5,6,4,0,2,2,1,0,6,3,4,0,2,5,1,0,5,6,4,0,2] : Array Nat).getD (pack b c d e f) 0

def rule (a b c : Bool) := xor a (b || c)

theorem local_transfer : ∀ a b c d e f g : Bool,
    phi (rule a b c) (rule b c d) (rule c d e) (rule d e f) (rule e f g) + white c ≤
      phi b c d e f + 6 * white a := by decide

theorem potential_le : ∀ a b c d e : Bool, phi a b c d e ≤ 7 := by decide

def window (f : Int → Bool) (i : Int) := phi (f (i+1)) (f (i+2)) (f (i+3)) (f (i+4)) (f (i+5))

def count (w : Bool → Nat) (x : Nat → Int → Bool) (i : Int) : Nat → Nat
  | 0 => 0
  | n+1 => count w x i n + w (x n i)

theorem step (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (i : Int) :
    window (x (t+1)) i + white (x t (i+2)) ≤ window (x t) i + 6*white (x t i) := by
  unfold window
  simp only [update, show (i+1)-1 = i by omega,
    show (i+1)+1 = i+2 by omega,
    show (i+2)-1 = i+1 by omega,
    show (i+2)+1 = i+3 by omega,
    show (i+3)-1 = i+2 by omega,
    show (i+3)+1 = i+4 by omega,
    show (i+4)-1 = i+3 by omega,
    show (i+4)+1 = i+5 by omega,
    show (i+5)-1 = i+4 by omega,
    show (i+5)+1 = i+6 by omega]
  exact local_transfer _ _ _ _ _ _ _

theorem telescope (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) :
    window (x n) i + count white x (i+2) n ≤ window (x 0) i + 6 * count white x i n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := step x update n i
    simp only [count]
    omega

/-- White cells two sites to the right are bounded by six times left-site whites plus seven. -/
theorem two_site_transfer (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : count white x (i+2) n ≤ 6 * count white x i n + 7 := by
  have h := telescope x update n i
  have cap : window (x 0) i ≤ 7 := potential_le _ _ _ _ _
  omega

end TwoStepTransfer

#print axioms TwoStepTransfer.local_transfer
#print axioms TwoStepTransfer.telescope
#print axioms TwoStepTransfer.two_site_transfer

