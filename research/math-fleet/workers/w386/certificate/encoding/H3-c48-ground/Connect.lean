import Basis
import GroundConclusion

namespace W386Basis
open W386Symmetry W40Coloring

theorem countermodel {g : Coloring} (hg : ChildCounterexample true g) :
    ∃ v : Nat → Prop, ∀ j, j < 5594 → W386Resolution.Sat v (base j) := by
  obtain ⟨k,⟨hp,hn,h0,h1,h2,h3,h4,h5⟩,agree,lex⟩ := W386FixedLex.canonical hg
  refine ⟨W386FixedLex.assign k, satisfied (W386Ground.geometric agree hp hn ?_) lex⟩
  intro u hu
  simp only [W386Ground.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem finiteOutcome
    (contra : ∀ v : Nat → Prop, (∀ j, j < 5594 → W386Resolution.Sat v (base j)) → False)
    (g : Coloring) (hp : Packet g) (center : g 6 7 8 = true ∧ g 7 8 9 = true)
    (outside : g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) :
    Outcome g := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨v,hv⟩ := countermodel (g := g) ⟨hp, hn, center.1, center.2, outside⟩
  exact contra v hv
end W386Basis
#print axioms W386Basis.countermodel
#print axioms W386Basis.finiteOutcome
