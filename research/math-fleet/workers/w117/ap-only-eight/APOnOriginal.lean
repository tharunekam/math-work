import APTrue
import OriginalBridge

namespace GreenAPWindow

theorem model_APs (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    RedFree 278 f ∧ BlueFree 278 f := by
  constructor
  · intro a d hd lim ha hb hc
    apply GreenHitting.noTriple_of_cnf hf a d hd
    · simpa only [GreenHitting.extend, if_pos (show a < 278 by omega)] using ha
    · simpa only [GreenHitting.extend, if_pos (show a+d < 278 by omega)] using hb
    · simpa only [GreenHitting.extend, if_pos lim] using hc
  · intro a d hd lim
    obtain ⟨x, hx, hred⟩ := (GreenHitting.edges_of_cnf hf).long a d hd lim
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h17 : j < 17 := List.mem_range.mp hj
    have hm : j*d ≤ 16*d := Nat.mul_le_mul_right d (show j ≤ 16 by omega)
    refine ⟨⟨j,h17⟩, ?_⟩
    simpa only [GreenHitting.extend, if_pos (show a+j*d < 278 by omega)] using hred

theorem originalModel_all46 (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    AllExcluded f placements :=
  all46 (model_APs f hf).1 (model_APs f hf).2

theorem originalModel_placement_excluded (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) : ¬ ∀ x ∈ cells, f x = true :=
  excluded_member (originalModel_all46 f hf) hm

end GreenAPWindow
#print axioms GreenAPWindow.model_APs
#print axioms GreenAPWindow.originalModel_all46
#print axioms GreenAPWindow.originalModel_placement_excluded
