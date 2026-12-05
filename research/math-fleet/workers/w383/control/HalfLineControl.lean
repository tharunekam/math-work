import Init

namespace ControlledRule30

def rule (l c r : Bool) : Bool := xor l (c || r)

theorem undo : ∀ y d : Bool, xor (xor y d) d = y := by decide

/-- Columns reconstructed to the left of a nonnegative half-line. The zero
index is the original column zero, and index k represents integer site -k. -/
def back (p q : Nat → Bool) : Nat → Nat → Bool
  | 0 => p
  | 1 => fun t => xor (p (t+1)) (p t || q t)
  | k+2 => fun t => xor (back p q (k+1) (t+1)) (back p q (k+1) t || back p q k t)

def whole (x : Nat → Nat → Bool) (t : Nat) : Int → Bool
  | .ofNat j => x t j
  | .negSucc j => back (fun u => x u 0) (fun u => x u 1) (j+1) t

/-- The leftmost half-line input may be selected freely at each time. -/
theorem whole_update (x : Nat → Nat → Bool)
    (interior : ∀ t j, x (t+1) (j+1) = rule (x t j) (x t (j+1)) (x t (j+2)))
    (t : Nat) (i : Int) :
    whole x (t+1) i = rule (whole x t (i-1)) (whole x t i) (whole x t (i+1)) := by
  cases i with
  | ofNat j =>
    cases j with
    | zero =>
      change x (t+1) 0 = xor (xor (x (t+1) 0) (x t 0 || x t 1)) (x t 0 || x t 1)
      exact (undo _ _).symm
    | succ j =>
      have hcast : Int.ofNat (j+1) = Int.ofNat j + 1 := rfl
      rw [show Int.ofNat (j+1)-1 = Int.ofNat j by omega,
        show Int.ofNat (j+1)+1 = Int.ofNat (j+2) by rfl]
      exact interior t j
  | negSucc j =>
    let p : Nat → Bool := fun t => x t 0
    let q : Nat → Bool := fun t => x t 1
    cases j with
    | zero =>
      change back p q 1 (t+1) = xor (xor (back p q 1 (t+1)) (back p q 1 t || x t 0))
        (back p q 1 t || x t 0)
      exact (undo _ _).symm
    | succ j =>
      rw [show Int.negSucc (j+1)-1 = Int.negSucc (j+2) by omega,
        show Int.negSucc (j+1)+1 = Int.negSucc j by omega]
      change back p q (j+2) (t+1) = xor
        (xor (back p q (j+2) (t+1)) (back p q (j+2) t || back p q (j+1) t))
        (back p q (j+2) t || back p q (j+1) t)
      exact (undo _ _).symm

/-- Evolve any prescribed initial half-line with a boundary control depending
on the current row. -/
def controlled (chooseLeft : (Nat → Bool) → Bool) (seed : Nat → Bool) : Nat → Nat → Bool
  | 0 => seed
  | t+1 => fun j => match j with
    | 0 => rule (chooseLeft (controlled chooseLeft seed t))
        (controlled chooseLeft seed t 0) (controlled chooseLeft seed t 1)
    | a+1 => rule (controlled chooseLeft seed t a) (controlled chooseLeft seed t (a+1))
        (controlled chooseLeft seed t (a+2))

theorem controlled_interior (chooseLeft : (Nat → Bool) → Bool) (seed : Nat → Bool) (t j : Nat) :
    controlled chooseLeft seed (t+1) (j+1) = rule
      (controlled chooseLeft seed t j) (controlled chooseLeft seed t (j+1))
      (controlled chooseLeft seed t (j+2)) := by rfl

theorem controlled_whole_update (chooseLeft : (Nat → Bool) → Bool) (seed : Nat → Bool) :
    ∀ t i, whole (controlled chooseLeft seed) (t+1) i =
      rule (whole (controlled chooseLeft seed) t (i-1)) (whole (controlled chooseLeft seed) t i)
        (whole (controlled chooseLeft seed) t (i+1)) :=
  whole_update _ (controlled_interior chooseLeft seed)

end ControlledRule30

#print axioms ControlledRule30.whole_update
#print axioms ControlledRule30.controlled_whole_update
