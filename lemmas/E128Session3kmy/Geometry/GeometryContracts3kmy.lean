import OriginalSparseMesh

/-!
Independent type and data guards for the Fin 10 geometry continuation.
The conditional certificate premise is retained explicitly for all 1006 cells.
The result uses ordered edge energy, including both orientations of each edge.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace GeometryContracts3kmy
open scoped BigOperators

/-- Literal graph rows copied from the immutable original polytope input. -/
def literalRows : Fin 24 → Fin 10 → ℤ := ![
  ![1,0,0,0,0,0,0,0,0,0],
  ![0,1,0,0,0,0,0,0,0,0],
  ![0,0,1,0,0,0,0,0,0,0],
  ![0,0,0,1,0,0,0,0,0,0],
  ![0,0,0,0,1,0,0,0,0,0],
  ![0,0,0,0,0,1,0,0,0,0],
  ![0,0,0,0,0,0,1,0,0,0],
  ![0,0,0,0,0,0,0,1,0,0],
  ![0,0,0,0,0,0,0,0,1,0],
  ![0,0,0,0,0,0,0,0,0,1],
  ![-3,-3,-3,-3,2,2,2,2,2,2],
  ![-3,-3,-3,2,-3,2,2,2,2,2],
  ![-3,-3,2,-3,2,-3,2,2,2,2],
  ![-3,-3,2,2,-3,-3,2,2,2,2],
  ![-3,2,-3,2,-3,2,-3,2,2,2],
  ![2,-3,2,-3,2,-3,2,-3,2,2],
  ![2,2,-3,-3,2,2,2,2,-3,2],
  ![2,2,-3,2,2,2,-3,2,-3,2],
  ![2,2,2,-3,2,2,2,-3,-3,2],
  ![2,2,2,2,-3,-3,2,2,2,-3],
  ![2,2,2,2,-3,2,-3,2,2,-3],
  ![2,2,2,2,2,-3,2,-3,2,-3],
  ![2,2,2,2,2,2,-3,2,-3,-3],
  ![2,2,2,2,2,2,2,-3,-3,-3]]

/-- Literal neighbor masks of the original 17-edge Fin 10 graph. -/
def literalNeighbors : Array ℕ := #[896,832,672,592,392,324,170,85,51,15]

theorem rows_identity : W160ConcreteFan.rows = literalRows := rfl

theorem neighbors_identity : W160TenPacket.neighbors = literalNeighbors := rfl

/-- Exact finite-cover type, with row inequalities and barycentric coordinates expanded. -/
theorem heavy_mesh_literal (w : Fin 10 → ℝ)
    (hr : ∀ h : Fin 24, 0 ≤ ∑ x : Fin 10, w x * (literalRows h x : ℝ))
    (hmass : (∑ x : Fin 10, w x) = 1) :
    ∃ k : Fin 1006, ∃ a : Fin 10 → ℝ,
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ x : Fin 10,
        (∑ i : Fin 10, a i *
          ((W160ConcreteFan.vertices (W160ConcreteFan.archived k i) x : ℝ) / 60)) = w x := by
  exact W160ConcreteFan.heavy_mesh w hr hmass

/-- The meaning of one archived numerical certificate, stated without Good or Covers. -/
theorem certificate_meaning (k : Fin 1006) :
    W160TenCover.Good (W160ConcreteFan.packet k) ↔
      ∀ w : Fin 10 → ℝ,
        (∃ a : Fin 10 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
          ∀ x : Fin 10, (∑ i : Fin 10, a i *
            W160TenMeaning.mass (W160ConcreteFan.packet k) i x) = w x) →
        ∃ t : Fin 10 → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧
          (∑ x, t x) = 1/2 ∧
          (∑ x : Fin 10, ∑ y : Fin 10,
            if (literalNeighbors[x.val]!).testBit y.val = true then t x * t y else 0) ≤ 1/25 := by
  rfl

/-- Exact sparse-half type.  All 1006 numerical cell certificates remain hypotheses. -/
theorem sparse_of_cells_literal
    (cert : ∀ k : Fin 1006,
      ∀ v : Fin 10 → ℝ,
        (∃ a : Fin 10 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
          ∀ x : Fin 10, (∑ i : Fin 10, a i *
            W160TenMeaning.mass (W160ConcreteFan.packet k) i x) = v x) →
        ∃ t : Fin 10 → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ v x) ∧
          (∑ x, t x) = 1/2 ∧
          (∑ x : Fin 10, ∑ y : Fin 10,
            if (literalNeighbors[x.val]!).testBit y.val = true then t x * t y else 0) ≤ 1/25)
    (w : Fin 10 → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hmass : (∑ x, w x) = 1)
    (heavy : ∀ s : Fin 10 → Bool,
      (∀ i j : Fin 10, s i = true → s j = true →
        ¬(literalNeighbors[i.val]!).testBit j.val = true) →
      (∑ x : Fin 10, if s x then w x else 0) ≤ 2/5) :
    ∃ t : Fin 10 → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧
      (∑ x, t x) = 1/2 ∧
      (∑ x : Fin 10, ∑ y : Fin 10,
        if (literalNeighbors[x.val]!).testBit y.val = true then t x * t y else 0) ≤ 1/25 := by
  exact W160ConcreteFan.sparse_of_cells cert w hw hmass heavy

end GeometryContracts3kmy

#print axioms GeometryContracts3kmy.rows_identity
#print axioms GeometryContracts3kmy.neighbors_identity
#print axioms GeometryContracts3kmy.heavy_mesh_literal
#print axioms GeometryContracts3kmy.certificate_meaning
#print axioms GeometryContracts3kmy.sparse_of_cells_literal
