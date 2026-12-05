import Std.Tactic

namespace FourStrip

def bit (b : Bool) : Nat := if b then 1 else 0
def white (b : Bool) : Nat := if b then 0 else 1
def pack (a b c d e f g h : Bool) : Nat :=
  bit a + 2 * (bit b + 2 * (bit c + 2 * (bit d + 2 * (bit e + 2 * (bit f + 2 * (bit g + 2 * bit h))))))
def phi (i : Nat) : Nat :=
  (#[
    0, 0, 7, 7, 6, 6, 13, 13, 8, 8, 15, 15, 9, 9, 13, 13,
    2, 2, 9, 9, 5, 5, 12, 12, 11, 11, 13, 13, 13, 13, 11, 11,
    0, 0, 7, 7, 7, 7, 14, 14, 9, 9, 15, 15, 15, 15, 12, 12,
    8, 8, 10, 10, 8, 8, 15, 15, 11, 11, 12, 12, 12, 12, 15, 15,
    0, 0, 7, 7, 8, 8, 15, 15, 8, 8, 15, 15, 15, 15, 14, 14,
    8, 8, 15, 15, 8, 8, 15, 15, 15, 15, 12, 12, 12, 12, 15, 15,
    1, 1, 8, 8, 10, 10, 15, 15, 11, 11, 15, 15, 11, 11, 12, 12,
    3, 3, 10, 10, 5, 5, 12, 12, 10, 10, 15, 15, 10, 10, 11, 11,
    0, 0, 7, 7, 6, 6, 13, 13, 8, 8, 15, 15, 9, 9, 13, 13,
    2, 2, 9, 9, 5, 5, 12, 12, 11, 11, 13, 13, 13, 13, 11, 11,
    0, 0, 7, 7, 7, 7, 14, 14, 9, 9, 15, 15, 15, 15, 12, 12,
    8, 8, 10, 10, 8, 8, 15, 15, 10, 10, 12, 12, 10, 10, 15, 15,
    4, 4, 10, 10, 8, 8, 15, 15, 8, 8, 15, 15, 9, 9, 14, 14,
    2, 2, 9, 9, 5, 5, 12, 12, 11, 11, 15, 15, 13, 13, 11, 11,
    0, 0, 7, 7, 9, 9, 15, 15, 9, 9, 15, 15, 11, 11, 12, 12,
    3, 3, 10, 10, 8, 8, 15, 15, 10, 10, 12, 12, 10, 10, 11, 11
  ] : Array Nat).getD i 0

def rule (a b c : Bool) : Bool := xor a (b || c)
def mass (a b c d : Bool) : Nat := white a + white b + white c + white d

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ l a b c d e f g h r : Bool,
    phi (pack (rule l a b) (rule a b c) (rule b c d) (rule c d e)
      (rule d e f) (rule e f g) (rule f g h) (rule g h r)) + 11 ≤
      phi (pack a b c d e f g h) + 7 * mass a b c d := by decide

theorem bounded : ∀ a b c d e f g h : Bool, phi (pack a b c d e f g h) ≤ 15 := by decide

def window (f : Int → Bool) (i : Int) : Nat :=
  phi (pack (f i) (f (i+1)) (f (i+2)) (f (i+3)) (f (i+4)) (f (i+5)) (f (i+6)) (f (i+7)))

def stripe (f : Int → Bool) (i : Int) := mass (f i) (f (i+1)) (f (i+2)) (f (i+3))

def whiteCount (x : Nat → Int → Bool) (i : Int) : Nat → Nat
  | 0 => 0
  | n+1 => whiteCount x i n + stripe (x n) i

theorem window_step (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))) (t : Nat) (i : Int) :
    window (x (t+1)) i + 11 ≤ window (x t) i + 7 * stripe (x t) i := by
  unfold window stripe
  simp only [update, show (i+1)-1 = i by omega,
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
    show (i+6)+1 = i+7 by omega,
    show (i+7)-1 = i+6 by omega,
    show (i+7)+1 = i+8 by omega]
  exact certificate _ _ _ _ _ _ _ _ _ _

theorem cumulative (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) :
    window (x n) i + 11*n ≤ window (x 0) i + 7 * whiteCount x i n := by
  induction n with
  | zero => simp [whiteCount]
  | succ n ih =>
    have h := window_step x update n i
    simp only [whiteCount]
    omega

/-- Every four adjacent columns of every Rule 30 spacetime diagram have at least
(11 N - 15)/7 white cells across their first N time steps. -/
theorem four_column_lower_bound (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (i : Int) : 11*n ≤ 7 * whiteCount x i n + 15 := by
  have step := cumulative x update n i
  have cap : window (x 0) i ≤ 15 := bounded _ _ _ _ _ _ _ _
  omega

end FourStrip

#print axioms FourStrip.certificate
#print axioms FourStrip.window_step
#print axioms FourStrip.cumulative
#print axioms FourStrip.four_column_lower_bound
