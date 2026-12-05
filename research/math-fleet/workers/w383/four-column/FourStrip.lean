import Init

namespace FourStrip

def white (b : Bool) : Nat := if b then 0 else 1

/-- The seven rightward context bits. The potential does not use the leftmost target bit. -/
def phi (b c d e f g h : Bool) : Nat :=
  (if c then (if d then (if e then (if f then (if g then (if b then 11 else 10) else (if h then (if b then 15 else 10) else (if b then 15 else 12))) else (if g then (if h then (if b then 11 else 13) else (if b then 15 else 12)) else (if b then 11 else 13))) else (if f then (if g then (if b then 12 else 11) else (if b then 12 else 15)) else (if g then (if h then (if b then 14 else 9) else (if b then 14 else 15)) else (if b then 13 else 9)))) else (if e then (if f then (if g then (if h then (if b then 15 else 8) else (if b then 12 else 5)) else (if b then 15 else 8)) else (if g then (if h then (if b then 12 else 5) else (if b then 15 else 8)) else (if b then 12 else 5))) else (if f then (if g then (if h then (if b then 15 else 9) else (if b then 15 else 10)) else (if b then 14 else 7)) else (if g then (if b then 15 else 8) else (if b then 13 else 6))))) else (if d then (if e then (if f then (if g then (if h then (if b then 12 else 10) else (if b then 15 else 10)) else (if h then (if b then 12 else 10) else (if b then 12 else 11))) else (if g then (if h then (if b then 15 else 11) else (if b then 12 else 15)) else (if b then 13 else 11))) else (if f then (if g then (if h then (if b then 15 else 9) else (if b then 15 else 11)) else (if b then 15 else 9)) else (if b then 15 else 8))) else (if e then (if f then (if g then (if b then 10 else 3) else (if b then 10 else 8)) else (if g then (if h then (if b then 9 else 2) else (if b then 15 else 8)) else (if b then 9 else 2))) else (if f then (if g then (if h then (if b then 7 else 0) else (if b then 8 else 1)) else (if b then 7 else 0)) else (if g then (if h then (if b then 10 else 4) else (if b then 7 else 0)) else (if b then 7 else 0))))))

def rule (a b c : Bool) : Bool := xor a (b || c)
def mass (a b c d : Bool) : Nat := white a + white b + white c + white d

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ a b c d e f g h r : Bool,
    phi (rule a b c) (rule b c d) (rule c d e) (rule d e f)
      (rule e f g) (rule f g h) (rule g h r) + 11 ≤
      phi b c d e f g h + 7 * mass a b c d := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide

theorem bounded : ∀ b c d e f g h : Bool, phi b c d e f g h ≤ 15 := by
  intro b c
  cases b <;> cases c <;> decide

def window (f : Int → Bool) (i : Int) : Nat :=
  phi (f (i+1)) (f (i+2)) (f (i+3)) (f (i+4)) (f (i+5)) (f (i+6)) (f (i+7))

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
  exact certificate _ _ _ _ _ _ _ _ _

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
  have cap : window (x 0) i ≤ 15 := bounded _ _ _ _ _ _ _
  omega

end FourStrip

#print axioms FourStrip.certificate
#print axioms FourStrip.window_step
#print axioms FourStrip.cumulative
#print axioms FourStrip.four_column_lower_bound
