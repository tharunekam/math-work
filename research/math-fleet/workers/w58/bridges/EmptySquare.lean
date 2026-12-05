import OMAReductions.R_Erdos86_erdos_86_R2

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.EmptySquare

/-- Count an empty geometric square once per base vertex and ordered orientation. -/
noncomputable def emptyCount {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℕ :=
  let P : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter fun p => p.1 ≠ p.2
  let f2 : (Fin n → Bool) → Fin n → Fin n → (Fin n → Bool) := fun v i j =>
    Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)
  ((univ ×ˢ P).filter fun q =>
    ¬ H.Adj q.1 (Function.update q.1 q.2.1 (!q.1 q.2.1)) ∧
    ¬ H.Adj (Function.update q.1 q.2.2 (!q.1 q.2.2)) (f2 q.1 q.2.1 q.2.2) ∧
    ¬ H.Adj q.1 (Function.update q.1 q.2.2 (!q.1 q.2.2)) ∧
    ¬ H.Adj (Function.update q.1 q.2.1 (!q.1 q.2.1)) (f2 q.1 q.2.1 q.2.2)).card

/-- Count rooted, ordered faces whose only two edges are opposite. -/
noncomputable def oppositeCount {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℕ :=
  let P : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter fun p => p.1 ≠ p.2
  let f2 : (Fin n → Bool) → Fin n → Fin n → (Fin n → Bool) := fun v i j =>
    Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)
  ((univ ×ˢ P).filter fun q =>
    (H.Adj q.1 (Function.update q.1 q.2.1 (!q.1 q.2.1)) ∧
     H.Adj (Function.update q.1 q.2.2 (!q.1 q.2.2)) (f2 q.1 q.2.1 q.2.2) ∧
     ¬ H.Adj q.1 (Function.update q.1 q.2.2 (!q.1 q.2.2)) ∧
     ¬ H.Adj (Function.update q.1 q.2.1 (!q.1 q.2.1)) (f2 q.1 q.2.1 q.2.2)) ∨
    (¬ H.Adj q.1 (Function.update q.1 q.2.1 (!q.1 q.2.1)) ∧
     ¬ H.Adj (Function.update q.1 q.2.2 (!q.1 q.2.2)) (f2 q.1 q.2.1 q.2.2) ∧
     H.Adj q.1 (Function.update q.1 q.2.2 (!q.1 q.2.2)) ∧
     H.Adj (Function.update q.1 q.2.1 (!q.1 q.2.1)) (f2 q.1 q.2.1 q.2.2))).card

noncomputable def meanDegree {n : ℕ} (H : SimpleGraph (Fin n → Bool)) : ℝ :=
  2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n

/-- An edge surplus forces many entirely empty squares, even after accounting for
the finite-dimensional diagonal contribution. -/
theorem empty_square_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    4 * (2 : ℝ) ^ n * (meanDegree H - (n : ℝ) / 2) ^ 2 ≤
      (2 : ℝ) ^ n * n + (emptyCount H : ℝ) := by
  have h := OMA.R_Erdos86_erdos_86_R2.empty_square_excess H hH hfree
  change 4 * (2 : ℝ) ^ n * ((meanDegree H - (n : ℝ) / 2) ^ 2 - (n : ℝ) / 4) +
    4 * (∑ v : Fin n → Bool, ((H.degree v : ℝ) - meanDegree H) ^ 2) =
    (emptyCount H : ℝ) - (oppositeCount H : ℝ) at h
  have hv : 0 ≤ ∑ v : Fin n → Bool, ((H.degree v : ℝ) - meanDegree H) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have ho : (0 : ℝ) ≤ (oppositeCount H : ℝ) := by positivity
  linarith only [h, hv, ho]

/-- If every face has an edge, the square-free mean degree is within sqrt(n)/2 of half. -/
theorem no_empty_square_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) (h0 : emptyCount H = 0) :
    4 * (meanDegree H - (n : ℝ) / 2) ^ 2 ≤ n := by
  have h := empty_square_bound H hH hfree
  rw [h0, Nat.cast_zero, add_zero] at h
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  linear_combination h

end MathFleet.W58.EmptySquare

#print axioms MathFleet.W58.EmptySquare.empty_square_bound
#print axioms MathFleet.W58.EmptySquare.no_empty_square_bound
