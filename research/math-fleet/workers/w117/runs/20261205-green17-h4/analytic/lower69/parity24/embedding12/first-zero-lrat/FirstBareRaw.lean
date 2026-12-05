import FirstZeroRaw

namespace Green17FirstZero

def bareClauses : List Clause :=
  (symbolic 1 false).filter (fun c => c!=[neg (.cell 138)])

def sourceBare : Std.Sat.CNF Nat :=
  ⟨((bareClauses.map encode).filter keep).toArray⟩

end Green17FirstZero
