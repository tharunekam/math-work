import Mathlib

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


theorem adj_symmetric : ∀ x y : V, adj x y ↔ adj y x := by decide
theorem adj_triangle_free :
    ∀ x y z : V, adj x y → adj y z → ¬ adj x z := by decide
end MathFleetVegaStructure
namespace MathFleetCanonicalVega

open scoped Classical

def graph : SimpleGraph MathFleetVegaStructure.V where
  Adj := MathFleetVegaStructure.adj
  symm := ⟨fun x y h => (MathFleetVegaStructure.adj_symmetric x y).mp h⟩
  loopless := ⟨fun x h => MathFleetVegaStructure.adj_triangle_free x x x h h h⟩

instance : DecidableRel graph.Adj := by
  change DecidableRel MathFleetVegaStructure.adj
  infer_instance

end MathFleetCanonicalVega

namespace VegaSparseHalfCertificate
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Finite data for a mask with one bipartite component, one pivot-neighbor
class and one isolated filler class. Edges may be missing inside the allowed
bipartite component; containment is the only required graph condition. -/
structure FourAggregatePattern (G : SimpleGraph V) where
  mask : Finset V
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  pivot : V
  partition : mask = A ∪ B ∪ C ∪ D
  disAB : Disjoint A B
  disAC : Disjoint A C
  disAD : Disjoint A D
  disBC : Disjoint B C
  disBD : Disjoint B D
  disCD : Disjoint C D
  pivot_not_mem : pivot ∉ mask
  inside : ∀ u ∈ mask, ∀ v ∈ mask, G.Adj u v →
    (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
  pivot_neighbors : ∀ u ∈ mask, G.Adj pivot u → u ∈ C

end VegaSparseHalfCertificate

namespace MathFleetFourAggregateVega
open VegaSparseHalfCertificate
abbrev V := MathFleetVegaStructure.V
abbrev graph := MathFleetCanonicalVega.graph

/-- Use an explicit arithmetic decision procedure, independently of any
Classical decision instance installed for the canonical SimpleGraph. -/
local instance patternAdjDecidable : DecidableRel MathFleetVegaStructure.adj := by
  intro u v
  cases u <;> cases v <;> unfold MathFleetVegaStructure.adj <;> infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Compact finite data in the same order as the external exact catalog. -/
structure PatternCode where
  mask : ℕ
  pivot : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  deriving DecidableEq

def vertexIndex : V → ℕ
  | Sum.inl i => i.val
  | Sum.inr i => 8+i.val

def decodeVertex (j : ℕ) : V :=
  if j < 8 then Sum.inl ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  else Sum.inr ⟨j % 8, Nat.mod_lt _ (by decide)⟩

def decodeMask (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => (m / 2^(vertexIndex v)) % 2 = 1)

/-- All graph conditions used by the generic energy upper bound.
No complete bipartite requirement is imposed on the two shore classes. -/
def IsValid (t : PatternCode) : Prop :=
  let I := decodeMask t.mask
  let A := decodeMask t.A
  let B := decodeMask t.B
  let C := decodeMask t.C
  let D := decodeMask t.D
  let j := decodeVertex t.pivot
  t.pivot < 16 ∧ I = A ∪ B ∪ C ∪ D ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
    Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧ j ∉ I ∧
    (∀ u ∈ I, ∀ v ∈ I, MathFleetVegaStructure.adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ u ∈ I, MathFleetVegaStructure.adj j u → u ∈ C)

set_option synthInstance.maxSize 1024 in
instance (t : PatternCode) : Decidable (IsValid t) := by
  letI d0 : Decidable (t.pivot < 16) := inferInstance
  letI d1 : Decidable (decodeMask t.mask = decodeMask t.A ∪ decodeMask t.B ∪ decodeMask t.C ∪ decodeMask t.D) := inferInstance
  letI d2 : Decidable (Disjoint (decodeMask t.A) (decodeMask t.B)) := inferInstance
  letI d3 : Decidable (Disjoint (decodeMask t.A) (decodeMask t.C)) := inferInstance
  letI d4 : Decidable (Disjoint (decodeMask t.A) (decodeMask t.D)) := inferInstance
  letI d5 : Decidable (Disjoint (decodeMask t.B) (decodeMask t.C)) := inferInstance
  letI d6 : Decidable (Disjoint (decodeMask t.B) (decodeMask t.D)) := inferInstance
  letI d7 : Decidable (Disjoint (decodeMask t.C) (decodeMask t.D)) := inferInstance
  letI d8 : Decidable (decodeVertex t.pivot ∉ decodeMask t.mask) := inferInstance
  letI d9 : Decidable (∀ u ∈ decodeMask t.mask, ∀ v ∈ decodeMask t.mask, MathFleetVegaStructure.adj u v →
    (u ∈ decodeMask t.A ∧ v ∈ decodeMask t.B) ∨ (u ∈ decodeMask t.B ∧ v ∈ decodeMask t.A)) := inferInstance
  letI d10 : Decidable (∀ u ∈ decodeMask t.mask, MathFleetVegaStructure.adj (decodeVertex t.pivot) u → u ∈ decodeMask t.C) := inferInstance
  dsimp only [IsValid]
  infer_instance

def decodePattern (t : PatternCode) (h : IsValid t) :
    FourAggregatePattern graph := by
  rcases h with ⟨_, hp, hAB, hAC, hAD, hBC, hBD, hCD, hj, hi, hn⟩
  exact {
    mask := decodeMask t.mask
    A := decodeMask t.A
    B := decodeMask t.B
    C := decodeMask t.C
    D := decodeMask t.D
    pivot := decodeVertex t.pivot
    partition := hp
    disAB := hAB
    disAC := hAC
    disAD := hAD
    disBC := hBC
    disBD := hBD
    disCD := hCD
    pivot_not_mem := hj
    inside := hi
    pivot_neighbors := hn
  }


theorem first_record_valid : IsValid ⟨344,14,8,64,256,16⟩ := by decide
end MathFleetFourAggregateVega
