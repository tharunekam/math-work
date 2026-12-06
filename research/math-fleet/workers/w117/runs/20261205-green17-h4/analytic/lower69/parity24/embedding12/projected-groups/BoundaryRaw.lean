import FirstZeroRaw

namespace Green17FirstZero.Boundary

def points : List Nat := [8,25,30,47,54,63,76,92,93,106,115,131]
def band (s w : Nat) : Clause := (List.range w).map fun j=>pos (.cell (s+j))
def context : List Clause :=
  [[pos .top],[neg .bot],[neg (.count 139 13)],[pos (.count 139 12)],
    band 0 9,band 131 8,block points]
def physical : List Clause :=
  geometry 2 false ++ geometry 16 true ++ transitions ++ intervals ++ context
def source : Std.Sat.CNF Nat :=
  ⟨((physical.map encode).filter keep).toArray⟩

end Green17FirstZero.Boundary
