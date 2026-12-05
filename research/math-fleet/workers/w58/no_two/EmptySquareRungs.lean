import Mathlib

open scoped BigOperators

namespace MathFleet.W58.EmptySquareRungs

/-- Retained edge counts permitted on a square with no two-edge or full face. -/
def Allowed (s : ℕ) : Prop := s = 0 ∨ s = 1 ∨ s = 3

/-- Four rungs above an empty square cannot contain three retained edges when
the four side faces and the top face have permitted edge counts. -/
theorem rung_sum_le_two (x y z w a b c d : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hw : w ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hxy : Allowed (x + y + a))
    (hxz : Allowed (x + z + b))
    (hyw : Allowed (y + w + c))
    (hzw : Allowed (z + w + d))
    (htop : Allowed (a + b + c + d)) :
    x + y + z + w ≤ 2 := by
  unfold Allowed at *
  omega

/-- Two distinct boundary edges cannot both have a detour on the same
transverse axis when the total number of retained rungs is at most two. -/
theorem detour_count_le_one (x y z w a b c d : ℕ)
    (h : x + y + z + w ≤ 2) :
    (if x = 1 ∧ y = 1 ∧ a = 1 then 1 else 0) +
      (if x = 1 ∧ z = 1 ∧ b = 1 then 1 else 0) +
      (if y = 1 ∧ w = 1 ∧ c = 1 then 1 else 0) +
      (if z = 1 ∧ w = 1 ∧ d = 1 then 1 else 0) ≤ (1 : ℕ) := by
  split_ifs <;> omega

#print axioms rung_sum_le_two
#print axioms detour_count_le_one

/-- Retained count on a four-element list of edge slots. -/
def count4 (e : Fin 12 → Bool) (a b c d : Fin 12) : ℕ :=
  (if e a then 1 else 0) + (if e b then 1 else 0) +
    (if e c then 1 else 0) + (if e d then 1 else 0)

/-- The six faces of the three-cube, with axis-major edge indexing. -/
def faceCount (e : Fin 12 → Bool) (f : Fin 6) : ℕ :=
  match f.val with
  | 0 => count4 e 0 1 4 5
  | 1 => count4 e 2 3 6 7
  | 2 => count4 e 0 2 8 9
  | 3 => count4 e 1 3 10 11
  | 4 => count4 e 4 6 8 10
  | _ => count4 e 5 7 9 11

/-- Edges transverse to the given three-cube face. -/
def rungCount (e : Fin 12 → Bool) (f : Fin 6) : ℕ :=
  if f.val < 2 then count4 e 8 9 10 11
  else if f.val < 4 then count4 e 4 5 6 7
  else count4 e 0 1 2 3

/-- Total positive rung excess over empty faces. Natural subtraction takes
the positive part. -/
def rungBudget (e : Fin 12 → Bool) : ℕ :=
  ∑ f : Fin 6, if faceCount e f = 0 then rungCount e f - 2 else 0

/-- Number of faces with exactly two retained edges. -/
def twoFaceCount (e : Fin 12 → Bool) : ℕ :=
  ∑ f : Fin 6, if faceCount e f = 2 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Exact three-cube budget for every assignment of the twelve Boolean
edge flags. -/
theorem q3_budget :
    ∀ e : Fin 12 → Bool,
      (∀ f : Fin 6, faceCount e f ≤ 3) →
      rungBudget e ≤ 2 * twoFaceCount e := by
  decide +kernel

#print axioms q3_budget

end MathFleet.W58.EmptySquareRungs
