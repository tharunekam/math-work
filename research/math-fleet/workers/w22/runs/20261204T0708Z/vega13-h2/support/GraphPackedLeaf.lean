import PackedLeaf
import GraphMatrixBridge

/-!
# A checked packed certificate leaf gives an actual Vega13 sparse half

This adapter connects decoded endpoint data, clearing-denominator feasibility
forms, packed quadratic comparison, and the exact graph witness constructor.
The remaining inputs are a concrete leaf's data checks and regional hypotheses.
-/

namespace W22Vega13.GraphPackedLeaf

open scoped BigOperators

structure Endpoint where
  full : Finset Vertex
  partialVertex : Vertex
  packedValue : ℤ

def matrixEntry (e : Endpoint) : PackedMatrix.MatrixEntry :=
  ⟨GraphMatrixBridge.endpoint e.full e.partialVertex, e.packedValue⟩

def entries (ts : List (ℕ × Endpoint)) : List (ℕ × PackedMatrix.MatrixEntry) :=
  ts.map fun t => (t.1, matrixEntry t.2)

def upperGap (e : Endpoint) : QuadraticCertificate.Linear 13 := fun i =>
  2 * (GraphMatrixBridge.indicator e.full i +
    GraphMatrixBridge.indicator {e.partialVertex} i) - 1

theorem eval_upperGap (w : Vertex → ℝ) (e : Endpoint) :
    QuadraticCertificate.evalLinear (upperGap e) (GraphMatrixBridge.coordinates w) =
      2 * ((∑ x ∈ e.full, w x) + w e.partialVertex) - (∑ x, w x) := by
  have hv := GraphMatrixBridge.eval_indicator w {e.partialVertex}
  simp only [Finset.sum_singleton] at hv
  rw [← GraphMatrixBridge.eval_indicator w e.full, ← hv, ← GraphMatrixBridge.eval_ones w]
  simp only [QuadraticCertificate.evalLinear, upperGap, GraphMatrixBridge.ones,
    Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one,
    sub_mul, one_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem sparse_half_of_graph_leaf
    (w : Vertex → ℝ) (hw : Admissible w) (base guard bound : ℤ)
    (endpoints : List (ℕ × Endpoint)) (rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ endpoints,
      PackedRadix.Correct base bound (PackedMatrix.entry (matrixEntry t.2)))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hc : PackedMatrix.check base guard bound (entries endpoints) rhs = true)
    (hp : ∃ t ∈ endpoints, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs,
      0 ≤ QuadraticCertificate.eval t.2.matrix (GraphMatrixBridge.coordinates w))
    (hfeasible : ∀ t ∈ endpoints, 0 < t.1 →
      t.2.partialVertex ∉ t.2.full ∧
      0 ≤ QuadraticCertificate.evalLinear (GraphMatrixBridge.gap t.2.full)
        (GraphMatrixBridge.coordinates w) ∧
      0 ≤ QuadraticCertificate.evalLinear (upperGap t.2) (GraphMatrixBridge.coordinates w)) :
    SparseHalf w := by
  have hl' (t) (ht : t ∈ entries endpoints) :
      PackedRadix.Correct base bound (PackedMatrix.entry t.2) := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hp' : ∃ t ∈ entries endpoints, 0 < t.1 := by
    obtain ⟨u, hu, hpos⟩ := hp
    exact ⟨(u.1, matrixEntry u.2), List.mem_map.mpr ⟨u, hu, rfl⟩, hpos⟩
  apply PackedLeaf.packed_endpoint_leaf_sound (SparseHalf w) base guard bound (entries endpoints)
    rhs hl' hr (GraphMatrixBridge.coordinates w) (fun i => hw.nonneg _) hc hp' hgenerators
  intro t ht hpos hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hv, hA, hB⟩ := hfeasible u hu hpos
  rw [GraphMatrixBridge.eval_gap] at hA
  rw [eval_upperGap] at hB
  change 0 ≤ QuadraticCertificate.eval (GraphMatrixBridge.endpoint u.2.full u.2.partialVertex)
    (GraphMatrixBridge.coordinates w) at hq
  rw [GraphMatrixBridge.eval_endpoint] at hq
  exact sparse_half_of_certificate w hw ⟨u.2.full, u.2.partialVertex, hv, hA, hB, hq⟩

#print axioms eval_upperGap
#print axioms sparse_half_of_graph_leaf

end W22Vega13.GraphPackedLeaf
