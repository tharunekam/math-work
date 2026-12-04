import Mathlib

open scoped BigOperators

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

theorem letter_zero : letter 0 = .one := by
  rw [letter]

theorem letter_succ (n : ℕ) :
    letter (n + 1) =
      if (n + 1) % 2 = 0 then (image (letter ((n + 1) / 2))).1
      else (image (letter ((n + 1) / 2))).2 := by
  rw [letter]

theorem letter_even (n : ℕ) : letter (2 * n) = (image (letter n)).1 := by
  cases n with
  | zero => simp [letter_zero, image]
  | succ n =>
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h, letter_succ, if_pos (by omega)]
    rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega]

theorem letter_odd (n : ℕ) : letter (2 * n + 1) = (image (letter n)).2 := by
  rw [letter_succ, if_neg (by omega)]
  rw [show (2 * n + 1) / 2 = n by omega]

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

theorem det_eq_zero_of_kernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (hv : v ≠ 0) (hMv : M.mulVec v = 0) : M.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hMv⟩

theorem refute_of_rows {k n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (j : Fin n)
    (hj : v j ≠ 0)
    (hrows : ∀ i : Fin n, (∑ t : Fin n, entry (k + i.val + t.val) * v t) = 0) :
    ¬ conjecture := by
  have hv : v ≠ 0 := fun h => hj (congrFun h j)
  have hMv : (shiftedHankel k n).mulVec v = 0 := by
    funext i
    exact hrows i
  intro h
  exact h k n hn (det_eq_zero_of_kernel _ v hv hMv)

#print axioms letter_zero
#print axioms letter_even
#print axioms letter_odd
#print axioms det_eq_zero_of_kernel
#print axioms refute_of_rows

#eval (List.range 16).map entry

end ShallitFourLetter
