import FiniteLower
import ExtremalH2

namespace W241Bounds

open W40Coloring OrderedRun W241EndpointWitness

/-- Translate the seven original numerical hypotheses to the signed literals used
by the independent certificate. -/
theorem units_of_H2_signs {h : Coloring} (given : Extremal.Signs h) :
    W40Rules.UnitsHold h h2Units := by
  obtain ⟨a,b,c,d,e,f,g⟩ := given
  intro unit hu
  simp only [h2Units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g

private theorem enlarge {h : Coloring} {m u v : Nat} (uv : u ≤ v)
    (w : BoundedEvenSet h m u) : BoundedEvenSet h m v := by
  obtain ⟨lo,hi,s,card,range,span,even⟩ := w
  exact ⟨lo,hi,s,card,range,Nat.le_trans span uv,even⟩

/-- The exact minimum uniform hexagon span follows from the geometric outcome
of the fixed numerical clauses. The lower direction uses an explicit admissible
coloring and the upper direction treats the two joined shapes separately. -/
theorem sharp_H2_hexagon_iff_of_outcome
    (bounded : ∀ h : Coloring, Packet h → W40Rules.UnitsHold h h2Units → Outcome h)
    (bound : Nat) :
    (∀ h : Coloring, Extremal.Instance h → BoundedEvenSet h 6 bound) ↔ 12 ≤ bound := by
  constructor
  · intro uniform
    exact fiveThree_finset_lower (uniform (Extremal.paint colorBits) Extremal.firstInstance)
  · intro threshold h given
    obtain ⟨packet, signs, noPositiveFive, _, noNegativeSix⟩ := given
    have outcome := bounded h packet (units_of_H2_signs signs)
    have shapes := joined_of_outcome packet noPositiveFive noNegativeSix outcome
    rcases even_six_of_joined packet shapes with ⟨_, four⟩ | ⟨_, five⟩
    · exact enlarge (by omega) four
    · exact enlarge threshold five

#print axioms units_of_H2_signs
#print axioms sharp_H2_hexagon_iff_of_outcome

end W241Bounds
