import SinkGraphBridge
import WeightedSinkProfile

/-! Transfer equality in the uniform signed-axis objective to equality in the
central-binomial bound on the edge count of the corresponding cube graph. -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace MathFleet.W58.SinkGraphExtremum

open MathFleet.W58.SinkOutmap MathFleet.W58.WeightedSinkProfile
open MathFleet.W58.SinkGraphBridge

/-- Recover the parity orientation directly from the adjacency of a cube graph. -/
noncomputable def fromGraph {n : ℕ} (H : SimpleGraph (Cube (Fin n)))
    (x : Cube (Fin n)) (i : Fin n) : Bool :=
  decide (H.Adj x (Function.update x i (!x i)) ↔ Even (weight x))

theorem present_fromGraph {n : ℕ} (H : SimpleGraph (Cube (Fin n))) (x : Cube (Fin n))
    (i : Fin n) :
    present (fromGraph H) x i ↔ H.Adj x (Function.update x i (!x i)) := by
  simp only [present, fromGraph, decide_eq_true_eq]
  tauto

theorem fromGraph_graph {n : ℕ} (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    fromGraph (graph F hF) = F := by
  funext x i
  cases h : F x i <;> by_cases hp : Even (weight x) <;>
    simp [fromGraph, graph_adj, present, hp, h]

theorem recover_graph {n : ℕ} (H : SimpleGraph (Cube (Fin n))) (hH : H ≤ hypercube n)
    (hs : Separates (fromGraph H)) : graph (fromGraph H) hs = H := by
  ext x y
  constructor
  · rintro ⟨i, rfl, hp⟩
    exact (present_fromGraph H x i).mp hp
  · intro ha
    obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH ha)
    subst y
    exact (graph_adj _ hs x i).mpr ((present_fromGraph H x i).mpr ha)

theorem central_upper_of_separating_graph {n : ℕ} (H : SimpleGraph (Cube (Fin (n+1))))
    (hH : H ≤ hypercube (n+1)) (hs : Separates (fromGraph H)) :
    (4 : ℤ) * (H.edgeSet.ncard : ℤ) - 2^(n+1) * ((n : ℤ)+1) ≤
      2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  simpa only [recover_graph H hH hs] using graph_central_upper n (fromGraph H) hs

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem score_ones (y : Cube ι) :
    score (fun _ : ι => (1 : ℝ)) y = (signedWeight y : ℝ) := by
  have hn : weight y = ∑ i, (if y i = true then (1 : ℕ) else 0) :=
    Finset.card_filter _ _
  have hr : (∑ i, ((if y i = true then (1 : ℕ) else 0 : ℕ) : ℝ)) = (weight y : ℝ) := by
    exact_mod_cast hn.symm
  have hs (i : ι) :
      bitSign (y i) = 2 * ((if y i = true then (1 : ℕ) else 0 : ℕ) : ℝ) - 1 := by
    cases h : y i <;> norm_num [bitSign]
  simp only [score, one_mul, hs, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hr]
  simp [signedWeight]

theorem real_centered (F : Cube ι → Cube ι) (x : Cube ι) :
    (centeredDegree F x : ℝ) = vertexSign x * (signedWeight (F x) : ℝ) := by
  by_cases h : Even (weight x)
  · simp [centeredDegree, retainedDegree, signedWeight, vertexSign, h]
  · have hw : weight (F x) ≤ Fintype.card ι := card_le_univ _
    have he : centeredDegree F x = -signedWeight (F x) := by
      simp only [centeredDegree, retainedDegree, if_neg h, signedWeight, Nat.cast_sub hw]
      ring
    rw [he]
    simp [vertexSign, h]

/-- Equality for the all-ones weight is exactly pointwise nonnegative centered degree. -/
theorem uniform_equality {F : Cube ι → Cube ι} (hF : Separates F)
    (h : (∑ i, (1 : ℝ) * rowTotal F i) = ∑ y : Cube ι, |score (fun _ => 1) y|) :
    (∑ x, centeredDegree F x) = ∑ y : Cube ι, |signedWeight y| := by
  apply (signed_eq_iff hF).mpr
  intro x
  have hp := (weighted_eq_iff hF (fun _ => 1)).mp h x
  rw [score_ones, ← real_centered] at hp
  exact_mod_cast hp

theorem graph_central_eq_of_uniform {n : ℕ}
    (F : Cube (Fin (n+1)) → Cube (Fin (n+1))) (hF : Separates F)
    (h : (∑ i, (1 : ℝ) * rowTotal F i) =
      ∑ y : Cube (Fin (n+1)), |score (fun _ => 1) y|) :
    (4 : ℤ) * ((graph F hF).edgeSet.ncard : ℤ) - 2^(n+1) * ((n : ℤ)+1) =
      2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  calc
    _ = ∑ x, centeredDegree F x := by
      simpa only [Nat.cast_add, Nat.cast_one] using signed_edge_count F hF
    _ = ∑ y : Cube (Fin (n+1)), |signedWeight y| := uniform_equality hF h
    _ = ∑ k ∈ range (n+2), ((n+1).choose k : ℤ) * |2*(k : ℤ)-((n : ℤ)+1)| := by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        abs_moment_choose (ι := Fin (n+1))
    _ = _ := abs_binomial_moment n

theorem exists_graph_of_uniform {n : ℕ}
    (h : ∃ F : Cube (Fin (n+1)) → Cube (Fin (n+1)), Separates F ∧
      (∑ i, (1 : ℝ) * rowTotal F i) = ∑ y : Cube (Fin (n+1)), |score (fun _ => 1) y|) :
    ∃ H : SimpleGraph (Fin (n+1) → Bool), H ≤ hypercube (n+1) ∧ Separates (fromGraph H) ∧
      (¬ cycleGraph 4 ⊑ H) ∧
      (4 : ℤ) * (H.edgeSet.ncard : ℤ) - 2^(n+1) * ((n : ℤ)+1) =
        2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  obtain ⟨F, hF, hs⟩ := h
  exact ⟨graph F hF, graph_le F hF, by simpa only [fromGraph_graph] using hF,
    graph_free F hF, graph_central_eq_of_uniform F hF hs⟩

#print axioms recover_graph
#print axioms central_upper_of_separating_graph
#print axioms graph_central_eq_of_uniform
#print axioms exists_graph_of_uniform

end MathFleet.W58.SinkGraphExtremum
