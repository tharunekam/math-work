import Mathlib

/-!
# Analytic triangle propagation: scalar interfaces

Candidate interfaces for SEVEN-VACANCY-TRIANGLE-PROPAGATION.md.
Not compiled in the present run. The Euclidean patch and exhaustive graph
certificates remain separate geometric and combinatorial obligations.
-/

namespace W57.TrianglePropagationBudget

/-- The strain identity for a symmetric two-by-two matrix on three unit
directions of a triangular lattice. The off-diagonal entry is b. -/
theorem triangle_strain_identity (a b c s : ℝ) (hs : s ^ 2 = 3) :
    a ^ 2 + (a / 4 + 3 * c / 4 + s * b / 2) ^ 2 +
      (a / 4 + 3 * c / 4 - s * b / 2) ^ 2 =
    (3 / 8) * ((a + c) ^ 2 + 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2)) := by
  calc
    _ = a ^ 2 + 2 * (a / 4 + 3 * c / 4) ^ 2 + s ^ 2 * b ^ 2 / 2 := by ring
    _ = _ := by rw [hs]; ring

theorem triangle_strain_lower (a b c s : ℝ) (hs : s ^ 2 = 3) :
    (3 / 4) * (a ^ 2 + 2 * b ^ 2 + c ^ 2) ≤
      a ^ 2 + (a / 4 + 3 * c / 4 + s * b / 2) ^ 2 +
        (a / 4 + 3 * c / 4 - s * b / 2) ^ 2 := by
  rw [triangle_strain_identity a b c s hs]
  nlinarith [sq_nonneg (a + c)]

/-- Scalar closure of the positive-stress, patch-extension and Korn estimates. -/
theorem energy_vanishes (Q T Tfull K ε : ℝ)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hKorn : Q ≤ 4 * Tfull)
    (hPatch : Tfull ≤ (1 + 4 * K) * T)
    (hStress : T ≤ 6 * ε * Q)
    (hSmall : 24 * (1 + 4 * K) * ε < 1) :
    Q = 0 := by
  have hcoef : 0 ≤ 1 + 4 * K := by linarith
  have hbound : Q ≤ (24 * (1 + 4 * K) * ε) * Q := by
    calc
      Q ≤ 4 * Tfull := hKorn
      _ ≤ 4 * ((1 + 4 * K) * T) :=
        mul_le_mul_of_nonneg_left hPatch (by norm_num)
      _ ≤ 4 * ((1 + 4 * K) * (6 * ε * Q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hStress hcoef) (by norm_num)
      _ = _ := by ring
  by_contra hne
  have hpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hne)
  have hlt := mul_lt_mul_of_pos_right hSmall hpos
  linarith

theorem seven_cluster_constant :
    (24 : ℝ) * (1 + 4 * (168 * (330000 : ℝ) ^ 2)) < 2 * 10 ^ 15 := by
  norm_num

theorem six_cluster_constant :
    (24 : ℝ) * (1 + 4 * (144 * (65000 : ℝ) ^ 2)) < 10 ^ 14 := by
  norm_num

/-- Disjoint categories: other, coherent non-independent, coherent independent
with a ring, and coherent independent ring-free. This avoids Nat subtraction. -/
theorem ringfree_exchange_budget
    (other dep ring rf h hcoh hind surplus τ : ℕ)
    (hAll : h = other + dep + ring + rf)
    (hCoh : hcoh = dep + ring + rf)
    (hInd : hind = ring + rf)
    (hLower : other + 2 * dep + 6 * ring + 8 * rf ≤ surplus)
    (hUpper : surplus + 1 ≤ τ) :
    h + hcoh + 4 * hind + 2 * rf + 1 ≤ τ := by
  omega

end W57.TrianglePropagationBudget
