import NoTwoIncidenceCNF
import FarCornerRup

/-! Read the oriented three-retained by two-missing obstruction on actual
adjacent vertex pairs of the five-dimensional Boolean cube. -/

open SimpleGraph
open scoped Classical

namespace MathFleet.W58.FarCornerFive

open MathFleet.W58.NoTwoIncidenceCNF MathFleet.W58.FarCornerRup

/-- All calls in the chart start at the endpoint having zero in bit i. -/
noncomputable def side (H : SimpleGraph (Cube 5)) (x i : Nat) : Bool :=
  decide (H.Adj (vertex 5 x) (vertex 5 (x+2^i)))

private abbrev laid (x i : Nat) : Prop :=
  edgeEndpoints 5 (CubeSat.edge 5 i x) = (x,x+2^i)

private theorem face_layout : ∀ (x : Fin 32) (i j : Fin 5), i < j →
    x.val.testBit i.val = false → x.val.testBit j.val = false →
    laid x.val i.val ∧ laid x.val j.val ∧
      laid (x.val+2^i.val) j.val ∧ laid (x.val+2^j.val) i.val := by
  decide +kernel

private theorem root_layout : ∀ i : Fin 5, laid 0 i.val := by decide +kernel

private theorem cross_layout : ∀ (i : Fin 3) (u : Fin 2),
    laid (2^i.val) (u.val+3) ∧ laid (2^(u.val+3)) i.val := by decide +kernel

private theorem slot_eq (H : SimpleGraph (Cube 5)) {x i : Nat} (h : laid x i) :
    slot (retained H) x i = side H x i := by
  change edgeEndpoints 5 (CubeSat.edge 5 i x) = (x,x+2^i) at h
  simp only [slot, retained, side, h]

/-- Every actual five-cube graph with the indicated three retained and two
missing root edges and all six far pairs has a square outside the
empty/parallel-two/three list. A square-free graph therefore has a singleton
or adjacent-two square. -/
theorem graph_impossible (H : SimpleGraph (Cube 5)) (ha : around (side H))
    (hr : rootType (side H)) (hf : cross (side H)) : False := by
  apply impossible (retained H)
  · intro x i j hij hxi hxj
    obtain ⟨a,b,c,d⟩ := face_layout x i j hij hxi hxj
    rw [slot_eq H a, slot_eq H b, slot_eq H c, slot_eq H d]
    exact ha x i j hij hxi hxj
  · intro i
    rw [slot_eq H (root_layout i)]
    exact hr i
  · intro i u
    obtain ⟨a,b⟩ := cross_layout i u
    rw [slot_eq H a, slot_eq H b]
    exact hf i u

#print axioms graph_impossible

end MathFleet.W58.FarCornerFive
