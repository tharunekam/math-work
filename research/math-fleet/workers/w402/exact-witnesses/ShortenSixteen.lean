import Ring16Placement
import Arc1
import Arc2
import Arc3
import Arc4
import Arc5
import Arc6
import Arc7
import Arc8

namespace W402.ShortCycleBound

open SimpleGraph

/-- On a sixteen-cycle with sufficient degrees, one of the two shorter powers occurs. -/
theorem shorten_sixteen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 16) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (ring : cycleGraph 16 ⊑ G) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨a,b,different,degrees⟩ := mark_two G M (by omega) few ordinary
  obtain ⟨d,positive,bounded,xs,place⟩ := place_sixteen G different cap ring
  have alternatives : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Arc1.exclude G cap floor degrees place
  · exact Arc2.exclude G cap floor degrees place
  · exact Arc3.exclude G cap floor degrees place
  · exact Arc4.exclude G cap floor degrees place
  · exact Arc5.exclude G cap floor degrees place
  · exact Arc6.exclude G cap floor degrees place
  · exact Arc7.exclude G cap floor degrees place
  · exact Arc8.exclude G cap floor degrees place

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.shorten_sixteen
