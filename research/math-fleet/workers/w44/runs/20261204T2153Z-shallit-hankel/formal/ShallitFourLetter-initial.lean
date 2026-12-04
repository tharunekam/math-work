import Mathlib

namespace ShallitFourLetter

inductive Letter where
  | one | two | three | four

def image (a : Letter) : Letter × Letter :=
  match a with
  | .one => (.one, .two)
  | .two => (.two, .three)
  | .three => (.one, .four)
  | .four => (.three, .two)

def letter : ℕ → Letter
  | 0 => .one
  | n + 1 =>
    let pair := image (letter ((n + 1) / 2))
    if (n + 1) % 2 = 0 then pair.1 else pair.2
termination_by n => n
decreasing_by omega

def entry (n : ℕ) : ℤ :=
  match letter n with
  | .one => 1
  | .two => 2
  | .three => 3
  | .four => 4

def shiftedHankel (k n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => entry (k + i.val + j.val)

def conjecture : Prop :=
  ∀ k n : ℕ, 0 < n → (shiftedHankel k n).det ≠ 0

end ShallitFourLetter
