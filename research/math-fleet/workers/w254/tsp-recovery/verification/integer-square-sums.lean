/-- Row and matrix sums obtained by the zero/successor equations for the natural index. -/
def squareRow (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) : Nat → ℝ
  | 0 => 0
  | j+1 => squareRow n w i j + effectiveWeight n w i j * effectiveWeight n w i j

def squareRows (n : Nat) (w : Nat → Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | i+1 => squareRows n w i + squareRow n w i n

def inputMagnitude (n : Nat) (w : Nat → Nat → ℝ) : ℝ := 1 + squareRows n w n

theorem squareRow_zero (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRow n w i 0 = 0 := rfl

theorem squareRow_succ (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    squareRow n w i (j+1) = squareRow n w i j + effectiveWeight n w i j * effectiveWeight n w i j := rfl

theorem squareRows_zero (n : Nat) (w : Nat → Nat → ℝ) : squareRows n w 0 = 0 := rfl

theorem squareRows_succ (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRows n w (i+1) = squareRows n w i + squareRow n w i n := rfl
