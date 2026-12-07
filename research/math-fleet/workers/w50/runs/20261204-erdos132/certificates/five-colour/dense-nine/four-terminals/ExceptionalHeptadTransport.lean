module
prelude
public import OrdinarySeedCore
public section

namespace Erdos132.DenseProjection.OrdinarySeed.Heptad

@[expose] def hue (map colour : Nat) : Nat := map / 4^colour % 4

@[expose] def chartOk (p : Nat) : Bool :=
  let indices := (List.range 7).map (atVertex p)
  decide indices.Nodup && indices.all (fun i => decide (i<7))

@[expose] def paletteOk (h : Nat) : Bool :=
  decide (((List.range 4).map (hue h)).Nodup) && decide (hue h 3=3)

@[expose] def agrees (root row word p h : Nat) : Bool :=
  (List.range 7).all fun i => (List.range 7).all fun j =>
    if i<j then decide (hue h (extended 6 root row (atVertex p i) (atVertex p j)) =
                          extended 7 word 0 i j) else true

@[expose] def aligned (root row word p h : Nat) : Bool :=
  chartOk p && (paletteOk h && agrees root row word p h)

/-- Each accepted concrete arithmetic chart preserves distinct vertices, the
exceptional colour and all ordinary colours, and every individual edge. -/
theorem transport {root row word p h : Nat} (proof : aligned root row word p h=true) :
    ((List.range 7).map (atVertex p)).Nodup ∧
    (∀ v∈(List.range 7).map (atVertex p), v<7) ∧
    ((List.range 4).map (hue h)).Nodup ∧ hue h 3=3 ∧
    ∀ i j : Nat, i<7 → j<7 → i<j →
      hue h (extended 6 root row (atVertex p i) (atVertex p j))=extended 7 word 0 i j := by
  obtain ⟨chart,rest⟩ := Bool.and_eq_true.mp proof
  obtain ⟨palette,cells⟩ := Bool.and_eq_true.mp rest
  obtain ⟨unique,inside⟩ := Bool.and_eq_true.mp chart
  obtain ⟨uniqueColours,fix⟩ := Bool.and_eq_true.mp palette
  refine ⟨of_decide_eq_true unique,?_,of_decide_eq_true uniqueColours,of_decide_eq_true fix,?_⟩
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp inside v hv)
  · intro i j hi hj hij
    have u := List.all_eq_true.mp cells i (List.mem_range.mpr hi)
    have v := List.all_eq_true.mp u j (List.mem_range.mpr hj)
    simp only [if_pos hij] at v
    exact of_decide_eq_true v

end Erdos132.DenseProjection.OrdinarySeed.Heptad
#print axioms Erdos132.DenseProjection.OrdinarySeed.Heptad.transport
