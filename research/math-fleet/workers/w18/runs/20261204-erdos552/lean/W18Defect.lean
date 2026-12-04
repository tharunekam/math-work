import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import W18Counting

/-!
Structural identities for the zero-codegree defect graph.
These are helper results for Erdős 552(ii); they do not assert the root conjecture.
-/

open scoped BigOperators
open Finset Matrix SimpleGraph

namespace W18Defect

variable {V : Type*} [Fintype V]

/-- Distinct vertices are joined when they have no common neighbor in `G`. -/
def defectGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ G.commonNeighbors v w = ∅
  symm.symm v w h := by
    exact ⟨h.1.symm, by simpa only [SimpleGraph.commonNeighbors_symm] using h.2⟩
  loopless.irrefl v h := h.1 rfl

noncomputable instance defectDecidable (G : SimpleGraph V) :
    DecidableRel (defectGraph G).Adj := Classical.decRel _

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem square_entry (v w : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) v w =
      (Fintype.card (G.commonNeighbors v w) : ℤ) := by
  simp only [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_apply]
  rw [← Set.toFinset_card]
  have hset : (G.commonNeighbors v w).toFinset =
      (G.neighborFinset v).filter (fun u => G.Adj u w) := by
    ext u
    simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.adj_comm]
  rw [hset]
  simp

variable [DecidableEq V]

/-- The exact adjacency-matrix identity; codegrees at most one are the only graph hypothesis. -/
theorem square_add_defect
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1) :
    G.adjMatrix ℤ * G.adjMatrix ℤ + (defectGraph G).adjMatrix ℤ =
      Matrix.diagonal (fun v => (G.degree v : ℤ) - 1) +
        Matrix.of (fun _ _ : V => (1 : ℤ)) := by
  ext v w
  by_cases hvw : v = w
  · subst w
    rw [Matrix.add_apply, SimpleGraph.adjMatrix_mul_self_apply_self]
    simp
  · have hsmall := hcodeg v w hvw
    rw [Matrix.add_apply, square_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hvw]
    simp only [Matrix.of_apply, zero_add, SimpleGraph.adjMatrix_apply]
    by_cases hempty : G.commonNeighbors v w = ∅
    · simp [defectGraph, hvw, hempty]
    · have hcpos : 0 < Fintype.card (G.commonNeighbors v w) := by
        rw [← Set.toFinset_card, Finset.card_pos]
        simpa using (Set.nonempty_iff_ne_empty.mpr hempty)
      have hc : Fintype.card (G.commonNeighbors v w) = 1 := by omega
      simp [defectGraph, hvw, hempty, hc]

#print axioms square_entry
#print axioms square_add_defect

/-- Exact local budget, without a regularity hypothesis. -/
theorem local_defect_degree
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    (v : V) :
    ((defectGraph G).degree v : ℤ) =
      (Fintype.card V : ℤ) + G.degree v - 1 -
        ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) := by
  let A := G.adjMatrix ℤ
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  let ones : V → ℤ := fun _ => 1
  have ha : A *ᵥ ones = fun u => (G.degree u : ℤ) := by
    funext u
    simp [A, ones]
  have haa : ((A * A) *ᵥ ones) v =
      ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) := by
    rw [← Matrix.mulVec_mulVec, ha]
    simp [A]
  have hj : (J *ᵥ ones) v = (Fintype.card V : ℤ) := by
    simp [J, ones, Matrix.mulVec, dotProduct]
  have he : ((defectGraph G).adjMatrix ℤ *ᵥ ones) v =
      ((defectGraph G).degree v : ℤ) := by simp [ones]
  have hdiag :
      (Matrix.diagonal (fun u => (G.degree u : ℤ) - 1) *ᵥ ones) v =
        (G.degree v : ℤ) - 1 := by simp [Matrix.mulVec_diagonal, ones]
  have hi := congrArg (fun M : Matrix V V ℤ => (M *ᵥ ones) v)
    (square_add_defect G hcodeg)
  change ((A * A + (defectGraph G).adjMatrix ℤ) *ᵥ ones) v =
    ((Matrix.diagonal (fun u => (G.degree u : ℤ) - 1) + J) *ᵥ ones) v at hi
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    haa, he, hdiag, hj] at hi
  linarith

/-- The exact excess budget around any chosen reference degree. -/
theorem local_excess_identity
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    (d : ℕ) (v : V) :
    ((defectGraph G).degree v : ℤ) +
      ((d : ℤ) - 1) * ((G.degree v : ℤ) - d) +
      ∑ u ∈ G.neighborFinset v, ((G.degree u : ℤ) - d) =
        (Fintype.card V : ℤ) - d * (d - 1) - 1 := by
  rw [local_defect_degree G hcodeg, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  ring

#print axioms local_defect_degree
#print axioms local_excess_identity

/-- The failure of the adjacency and defect matrices to commute is controlled
exactly by degree differences at nonadjacent vertex pairs. -/
theorem commutator_entry
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    (v w : V) :
    (G.adjMatrix ℤ * (defectGraph G).adjMatrix ℤ -
      (defectGraph G).adjMatrix ℤ * G.adjMatrix ℤ) v w =
        ((G.degree v : ℤ) - G.degree w) * (1 - G.adjMatrix ℤ v w) := by
  let A := G.adjMatrix ℤ
  let E := (defectGraph G).adjMatrix ℤ
  let D : Matrix V V ℤ := Matrix.diagonal (fun u => (G.degree u : ℤ) - 1)
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  have he : E = D + J - A * A := by
    have hi := square_add_defect G hcodeg
    change A * A + E = D + J at hi
    exact eq_sub_of_add_eq' hi
  have had : (A * D) v w = A v w * ((G.degree w : ℤ) - 1) := by
    simp [D, Matrix.mul_diagonal]
  have hda : (D * A) v w = ((G.degree v : ℤ) - 1) * A v w := by
    simp [D, Matrix.diagonal_mul]
  have haj : (A * J) v w = (G.degree v : ℤ) := by simp [A, J]
  have hja : (J * A) v w = (G.degree w : ℤ) := by simp [A, J]
  change (A * E - E * A) v w =
    ((G.degree v : ℤ) - G.degree w) * (1 - A v w)
  rw [he]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.sub_apply, Matrix.add_apply]
  rw [had, hda, haj, hja]
  ring

#print axioms commutator_entry

/-- The row degree of the defect graph, for a regular input graph. -/
theorem regular_defect_degree
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    {d : ℕ} (hregular : G.IsRegularOfDegree d) (v : V) :
    ((defectGraph G).degree v : ℤ) =
      (Fintype.card V : ℤ) + d - 1 - d * d := by
  let A := G.adjMatrix ℤ
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  let ones : V → ℤ := fun _ => 1
  have ha : A *ᵥ ones = fun _ => (d : ℤ) := by
    funext u
    simp [A, ones, hregular u]
  have haa : ((A * A) *ᵥ ones) v = (d : ℤ) * d := by
    rw [← Matrix.mulVec_mulVec, ha]
    simp [A, hregular v]
  have hj : (J *ᵥ ones) v = (Fintype.card V : ℤ) := by
    simp [J, ones, Matrix.mulVec, dotProduct]
  have he : ((defectGraph G).adjMatrix ℤ *ᵥ ones) v =
      ((defectGraph G).degree v : ℤ) := by simp [ones]
  have hdiag :
      (Matrix.diagonal (fun u => (G.degree u : ℤ) - 1) *ᵥ ones) v =
        (d : ℤ) - 1 := by simp [Matrix.mulVec_diagonal, ones, hregular v]
  have hi := congrArg (fun M : Matrix V V ℤ => (M *ᵥ ones) v)
    (square_add_defect G hcodeg)
  change ((A * A + (defectGraph G).adjMatrix ℤ) *ᵥ ones) v =
    ((Matrix.diagonal (fun u => (G.degree u : ℤ) - 1) + J) *ᵥ ones) v at hi
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    haa, he, hdiag, hj] at hi
  linarith

/-- Regularity makes the adjacency and defect matrices commute. -/
theorem regular_commute
    (hcodeg : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    {d : ℕ} (hregular : G.IsRegularOfDegree d) :
    G.adjMatrix ℤ * (defectGraph G).adjMatrix ℤ =
      (defectGraph G).adjMatrix ℤ * G.adjMatrix ℤ := by
  let A := G.adjMatrix ℤ
  let E := (defectGraph G).adjMatrix ℤ
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  have hdiag : Matrix.diagonal (fun v => (G.degree v : ℤ) - 1) =
      ((d : ℤ) - 1) • (1 : Matrix V V ℤ) := by
    ext v w
    by_cases h : v = w
    · subst w
      simp [hregular v]
    · simp [h]
  have he : E = ((d : ℤ) - 1) • (1 : Matrix V V ℤ) + J - A * A := by
    have hi := square_add_defect G hcodeg
    rw [hdiag] at hi
    change A * A + E = ((d : ℤ) - 1) • (1 : Matrix V V ℤ) + J at hi
    exact eq_sub_of_add_eq' hi
  have haj : A * J = J * A := by
    ext v w
    simp [A, J, hregular v, hregular w]
  change A * E = E * A
  rw [he]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc, haj]

#print axioms regular_defect_degree
#print axioms regular_commute

/-- The matrix identity specialized to the actual non-induced four-cycle condition. -/
theorem square_add_defect_of_c4free (hC4 : ¬ (SimpleGraph.cycleGraph 4).IsContained G) :
    G.adjMatrix ℤ * G.adjMatrix ℤ + (defectGraph G).adjMatrix ℤ =
      Matrix.diagonal (fun v => (G.degree v : ℤ) - 1) +
        Matrix.of (fun _ _ : V => (1 : ℤ)) :=
  square_add_defect G (fun _ _ h => W18Counting.card_commonNeighbors_le_one G hC4 h)

theorem regular_defect_degree_of_c4free
    (hC4 : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    {d : ℕ} (hregular : G.IsRegularOfDegree d) (v : V) :
    ((defectGraph G).degree v : ℤ) =
      (Fintype.card V : ℤ) + d - 1 - d * d :=
  regular_defect_degree G
    (fun _ _ h => W18Counting.card_commonNeighbors_le_one G hC4 h) hregular v

#print axioms square_add_defect_of_c4free
#print axioms regular_defect_degree_of_c4free

end W18Defect
