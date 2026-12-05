import Certificate
import SplitCases

namespace W40CoverLeaf
open W40Coloring W40Atoms W40Rules W40Bridge W40Dense W40PackedBoard W40Reflection

def anchor (f : Bool) : Triple := if f then (10,11,12) else (6,9,11)

def represents (l : Lit) (e : Label) : Bool :=
  decide (supported (.inl e.1)) && decide (denseIndex (.inl e.1) = l.1) && decide (e.2 = l.2)

def agrees (f s : Bool) (cube : List Lit) (q : Cube) : Bool :=
  (decide (((12,13,14),f) ∈ q) && decide ((anchor f,s) ∈ q)) &&
    cube.all fun l => q.any (represents l)

theorem exactLeaf {f s : Bool} {cube : List Lit} {q : Cube}
    (proved : W40SplitCases.Concludes f s cube) (good : agrees f s cube q = true) :
    Needed Target (.leaf true) q := by
  intro h hq hp h67 h78 hl hr
  obtain ⟨anchors, hcube⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp anchors
  have af : h 12 13 14 = f := hq _ (of_decide_eq_true ha)
  have ab := hq (anchor f,s) (of_decide_eq_true hb)
  have bs : (if f then h 10 11 12 else h 6 9 11) = s := by
    cases f <;> simpa [anchor,value] using ab
  apply proved hp (W40Cases.unitsFor_hold f s h67 h78 hl hr af bs)
  intro l hlit
  obtain ⟨e,he,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcube l hlit)
  obtain ⟨look,pol⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨hs,idx⟩ := Bool.and_eq_true_iff.mp look
  have index : denseIndex (.inl e.1) = l.1 := of_decide_eq_true idx
  have sign : e.2 = l.2 := of_decide_eq_true pol
  rw [← index, dense_literal (W40FastGeometry.atom_inverse (of_decide_eq_true hs)), ← sign]
  exact hq e he

end W40CoverLeaf
#print axioms W40CoverLeaf.exactLeaf
