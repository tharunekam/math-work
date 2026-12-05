import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-! Four-vertex subsets that induce exactly one edge. -/

namespace W390

variable {V : Type*} [Fintype V] [DecidableEq V]

def singleFour (H : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 4).filter (fun S => (H.hypergraphInduce S).card = 1)

theorem mem_singleFour {H : Finset (Finset V)} {S : Finset V} :
    S ∈ singleFour H ↔ S.card = 4 ∧ (H.hypergraphInduce S).card = 1 := by
  simp [singleFour, Finset.mem_powersetCard]

end W390
