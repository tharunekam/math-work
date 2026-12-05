import Mathlib

/-!
# Transverse edges in a square-free two-layer graph

Each retained crossing edge is represented by its site. In the graph induced by
those sites, a transverse edge retained in both layers gives a copy of C₄.
-/

open SimpleGraph
open scoped Classical

namespace W58.Erdos86

variable {V : Type*}

/-- Four specified edges of a rectangle in two layers embed the four-cycle. -/
theorem rectangle_contains_four_cycle (H : SimpleGraph (Bool × V)) {a b : V}
    (ha : H.Adj (false, a) (true, a)) (hb : H.Adj (false, b) (true, b))
    (hlo : H.Adj (false, a) (false, b)) (hhi : H.Adj (true, a) (true, b)) :
    cycleGraph 4 ⊑ H := by
  classical
  have hba : b ≠ a := by
    rintro rfl
    exact H.irrefl _ hlo
  let vertex : Fin 4 → Bool × V := ![(false, a), (false, b), (true, b), (true, a)]
  let index : Bool × V → Fin 4 := fun p =>
    if p.1 then (if p.2 = a then 3 else 2) else (if p.2 = a then 0 else 1)
  have hinj : Function.LeftInverse index vertex := by
    intro i
    fin_cases i <;> simp [index, vertex, hba]
  refine ⟨⟨⟨vertex, ?_⟩, hinj.injective⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact ha
    | exact ha.symm
    | exact hb
    | exact hb.symm
    | exact hlo
    | exact hlo.symm
    | exact hhi
    | exact hhi.symm
    | exfalso; revert hij; decide

/-- After restricting to crossing sites, the two horizontal edge sets are disjoint. -/
theorem disjoint_transverse_layers (H : SimpleGraph (Bool × V)) (hfree : ¬cycleGraph 4 ⊑ H)
    (base : Finset (V × V))
    (hcross : ∀ e ∈ base, H.Adj (false, e.1) (true, e.1) ∧ H.Adj (false, e.2) (true, e.2)) :
    Disjoint (base.filter (fun e => H.Adj (false, e.1) (false, e.2)))
      (base.filter (fun e => H.Adj (true, e.1) (true, e.2))) := by
  apply Finset.disjoint_left.mpr
  intro e hl hu
  obtain ⟨he, hlo⟩ := Finset.mem_filter.mp hl
  have hhi := (Finset.mem_filter.mp hu).2
  obtain ⟨ha, hb⟩ := hcross e he
  exact hfree (rectangle_contains_four_cycle H ha hb hlo hhi)

#print axioms rectangle_contains_four_cycle
#print axioms disjoint_transverse_layers

end W58.Erdos86
