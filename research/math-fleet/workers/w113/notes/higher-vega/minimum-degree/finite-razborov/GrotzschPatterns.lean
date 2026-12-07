import Mathlib.Tactic

namespace W113.JinEndpoint

def templateRow : Fin 11 → ℕ := ![594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033, 992]
def weight : Fin 11 → ℕ := ![3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 4]
def adjacent (i j : Fin 11) : Bool := (templateRow i).testBit j.val

def profile (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Fin 11 → Bool := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]

def valid (r : Fin 11 → Bool) : Prop :=
  (!(r 0 && r 1)) = true ∧
  (!(r 1 && r 2)) = true ∧
  (!(r 2 && r 3)) = true ∧
  (!(r 3 && r 4)) = true ∧
  (!(r 4 && r 0)) = true ∧
  (!(r 5 && r 1)) = true ∧
  (!(r 5 && r 4)) = true ∧
  (!(r 10 && r 5)) = true ∧
  (!(r 6 && r 2)) = true ∧
  (!(r 6 && r 0)) = true ∧
  (!(r 10 && r 6)) = true ∧
  (!(r 7 && r 3)) = true ∧
  (!(r 7 && r 1)) = true ∧
  (!(r 10 && r 7)) = true ∧
  (!(r 8 && r 4)) = true ∧
  (!(r 8 && r 2)) = true ∧
  (!(r 10 && r 8)) = true ∧
  (!(r 9 && r 0)) = true ∧
  (!(r 9 && r 3)) = true ∧
  (!(r 10 && r 9)) = true

instance (r : Fin 11 → Bool) : Decidable (valid r) := by
  unfold valid
  infer_instance

def score (r : Fin 11 → Bool) : ℕ :=
  3 * ((r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat + (r 4).toNat) +
  2 * ((r 5).toNat + (r 6).toNat + (r 7).toNat + (r 8).toNat + (r 9).toNat) + 4 * (r 10).toNat

end W113.JinEndpoint
