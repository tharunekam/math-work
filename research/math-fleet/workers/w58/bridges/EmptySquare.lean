import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Empty squares and the Erdős 86 density threshold

The pinned R2 face-count identity gives the original density conclusion for
subgraphs that meet every coordinate square.
-/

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

/-- The density in the upstream normalization forces a square when the graph
also meets every coordinate face and the dimension exceeds the finite cutoff. -/
theorem root_without_empty_faces :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → emptyCount H = 0 →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  intro ε hε
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε ^ 2))
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  intro H hH h0 he
  by_contra hf
  have hs := no_empty_square_bound H hH hf h0
  have hn0 : 0 < n := by omega
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdim : (1 : ℝ) < (n : ℝ) * (4 * ε ^ 2) :=
    (div_lt_iff₀ hε2).mp (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have hn1 : n - 1 + 1 = n := by omega
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [← hn1]
    rw [pow_succ]
  have hd : (1 / 2 + ε) * (n : ℝ) ≤ meanDegree H := by
    unfold meanDegree
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hpow]
    linarith only [he]
  have hdiff : ε * n ≤ meanDegree H - (n : ℝ) / 2 := by linarith
  have hsquare := mul_self_le_mul_self (show 0 ≤ ε * (n : ℝ) by positivity) hdiff
  have hdim' := mul_lt_mul_of_pos_right hdim hp
  nlinarith only [hs, hsquare, hdim']

/-- The remaining regime has a positive proportion of entirely empty squares. -/
def DenseEmptyObligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
    H ≤ hypercube n →
    (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
    2 * ε ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (emptyCount H : ℝ) →
    cycleGraph 4 ⊑ H

/-- This reduction has the exact original target. A fixed positive density excess
in a square-free graph forces a quadratic-scale rooted empty-face count. -/
theorem reduce_to_many_empty_faces (remaining : DenseEmptyObligation) :
    type_of% @Erdos86.erdos_86 := by
  intro ε hε
  have heps : 0 < 2 * ε ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε ^ 2))
  filter_upwards [Filter.eventually_ge_atTop (N + 1), remaining ε hε] with n hn hcase
  intro H hH he
  by_contra hf
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : (1 : ℝ) < (n : ℝ) * (2 * ε ^ 2) :=
    (div_lt_iff₀ heps).mp (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have hn1 : n - 1 + 1 = n := by omega
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [← hn1]
    rw [pow_succ]
  have hdegree : (1 / 2 + ε) * (n : ℝ) ≤ meanDegree H := by
    unfold meanDegree
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hpow]
    linarith only [he]
  have hdiff : ε * n ≤ meanDegree H - (n : ℝ) / 2 := by linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ ε * (n : ℝ) by positivity) hdiff
  have hsize := mul_lt_mul_of_pos_right hd hp
  have hl : 2 * ε ^ 2 * (n : ℝ) ^ 2 + n ≤ 4 * (meanDegree H - (n : ℝ) / 2) ^ 2 := by
    nlinarith only [hsize, hsq]
  have hscaled := mul_le_mul_of_nonneg_right hl (show 0 ≤ (2 : ℝ) ^ n by positivity)
  have hb := empty_square_bound H hH hf
  apply hf (hcase H hH he ?_)
  linarith only [hscaled, hb]

end MathFleet.W58.EmptySquare

#print axioms MathFleet.W58.EmptySquare.empty_square_bound
#print axioms MathFleet.W58.EmptySquare.no_empty_square_bound

#print axioms MathFleet.W58.EmptySquare.root_without_empty_faces

#print axioms MathFleet.W58.EmptySquare.reduce_to_many_empty_faces
