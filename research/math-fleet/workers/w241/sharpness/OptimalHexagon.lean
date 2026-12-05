import SharpHexagon
import FiniteLower
import ExtremalH2

namespace W241Bounds

open W40Coloring OrderedRun W241EndpointWitness

private theorem enlarge {h : Coloring} {m u v : Nat} (uv : u ≤ v)
    (w : BoundedEvenSet h m u) : BoundedEvenSet h m v := by
  obtain ⟨lo,hi,s,card,range,span,even⟩ := w
  exact ⟨lo,hi,s,card,range,Nat.le_trans span uv,even⟩

/-- Twelve is the smallest uniform endpoint difference for a six-point set
satisfying every four-point parity in the H2 instance. -/
theorem sharp_H2_hexagon_iff (bound : Nat) :
    (∀ h : Coloring, Extremal.Instance h → BoundedEvenSet h 6 bound) ↔ 12 ≤ bound := by
  constructor
  · intro uniform
    exact fiveThree_finset_lower (uniform (Extremal.paint colorBits) Extremal.firstInstance)
  · intro threshold h given
    obtain ⟨packet, signs, noPositiveFive, _, noNegativeSix⟩ := given
    obtain ⟨a,b,c,d,e,f,g⟩ := signs
    rcases sharp_H2_hexagon h packet noPositiveFive noNegativeSix a b c d e f g with
      ⟨_, four⟩ | ⟨_, five⟩
    · exact enlarge (by omega) four
    · exact enlarge threshold five

#print axioms sharp_H2_hexagon_iff

end W241Bounds
