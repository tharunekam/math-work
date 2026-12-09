import E19NineParent

namespace E19SharpMatching
open E19AutomaticExtension

def example : List Nat := [1092,2072,2053,529,265,44,644,1034,1184,2816,276]
def line (i : Fin 11) : Nat := example[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- A concrete eleven-triple family admits a disjoint pair, while no three
of its blocks are mutually disjoint. -/
theorem no_three :
    example.Nodup ∧ (∀ i, line i<2^12 ∧ (points (line i)).length=3) ∧
    (∀ i j, i≠j → (points (line i &&& line j)).length≤1) ∧
    (∃ i j, i≠j ∧ line i &&& line j=0) ∧
    (∀ i j k, ¬(line i &&& line j=0 ∧ line i &&& line k=0 ∧ line j &&& line k=0)) := by
  decide

end E19SharpMatching
#print axioms E19SharpMatching.no_three
