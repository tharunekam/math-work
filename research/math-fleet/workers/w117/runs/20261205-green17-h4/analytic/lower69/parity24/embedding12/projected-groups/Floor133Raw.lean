import FirstWidthRaw

namespace Green17FirstZero.Floor133

def countClauses : List Clause :=
  (List.range 133).flatMap fun i => (List.range 11).flatMap fun k => transition (i+1) (k+1)
def formula : List Clause :=
  geometricAt 133 2 false ++ geometricAt 133 16 true ++ countClauses ++
    [[pos .top],[neg .bot],[neg (.count 133 11)]]
def source : Std.Sat.CNF Nat :=
  ⟨((formula.map encode).filter keep).toArray⟩

end Green17FirstZero.Floor133
