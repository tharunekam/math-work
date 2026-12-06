import Mathlib

/-!
# The point–line excess identity

The incidence matrix and its transpose intertwine the two point-graph adjacency
matrices. For a square regular incidence relation the all-ones matrix also
intertwines them, so the same holds for the two excess polynomials.
-/

namespace Cage70.Excess

open Matrix Finset

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def ones (n : ℕ) : Square n := Matrix.of (fun _ _ => 1)

def incidence {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x l => if R x l = true then 1 else 0

def pointAdjacency {n : ℕ} (B : Square n) : Square n :=
  B * B.transpose - 3

def lineAdjacency {n : ℕ} (B : Square n) : Square n :=
  B.transpose * B - 3

def pointExcess {n : ℕ} (B : Square n) : Square n :=
  ones n + 5 - (pointAdjacency B) ^ 2

def lineExcess {n : ℕ} (B : Square n) : Square n :=
  ones n + 5 - (lineAdjacency B) ^ 2

theorem adjacency_intertwines {n : ℕ} (B : Square n) :
    pointAdjacency B * B = B * lineAdjacency B := by
  unfold pointAdjacency lineAdjacency
  noncomm_ring

theorem excess_intertwines {n : ℕ} (B : Square n) (h : ones n * B = B * ones n) :
    pointExcess B * B = B * lineExcess B := by
  have ab := adjacency_intertwines B
  have ab2 : (pointAdjacency B) ^ 2 * B = B * (lineAdjacency B) ^ 2 := by
    calc
      _ = pointAdjacency B * (pointAdjacency B * B) := by rw [pow_two, mul_assoc]
      _ = pointAdjacency B * (B * lineAdjacency B) := by rw [ab]
      _ = (pointAdjacency B * B) * lineAdjacency B := (mul_assoc _ _ _).symm
      _ = B * (lineAdjacency B) ^ 2 := by rw [ab, mul_assoc, pow_two]
  unfold pointExcess lineExcess
  rw [sub_mul, mul_sub, add_mul, mul_add, ab2, h]
  noncomm_ring

theorem ones_incidence {n d : ℕ} (R : Fin n → Fin n → Bool)
    (rows : ∀ x, (univ.filter (fun l => R x l = true)).card = d)
    (cols : ∀ l, (univ.filter (fun x => R x l = true)).card = d) :
    ones n * incidence R = incidence R * ones n := by
  classical
  ext x l
  simp only [Matrix.mul_apply, ones, incidence, Matrix.of_apply, one_mul, mul_one]
  have sum_indicator (p : Fin n → Bool) :
      (∑ i, if p i = true then (1 : ℤ) else 0) =
      ((univ.filter fun i => p i = true).card : ℤ) := by
    simp only [Finset.sum_boole]
  rw [sum_indicator, sum_indicator, rows, cols]

theorem cubic_incidence_excess {n : ℕ} (R : Fin n → Fin n → Bool)
    (rows : ∀ x, (univ.filter (fun l => R x l = true)).card = 3)
    (cols : ∀ l, (univ.filter (fun x => R x l = true)).card = 3) :
    pointExcess (incidence R) * incidence R = incidence R * lineExcess (incidence R) :=
  excess_intertwines _ (ones_incidence R rows cols)

end Cage70.Excess

#print axioms Cage70.Excess.cubic_incidence_excess
