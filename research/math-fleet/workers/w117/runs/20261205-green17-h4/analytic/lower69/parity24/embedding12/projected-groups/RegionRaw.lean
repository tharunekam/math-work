import FirstZeroRaw

namespace Green17FirstZero.Region

def prefixCells (known : List Nat) : List Clause :=
  (List.range ((known.getLast?.getD 0)+1)).map fun i => [(.cell i,decide (i∈known))]

def context (known : List Nat) (patterns : List (List Nat)) : List Clause :=
  [[pos .top],[neg .bot],[neg (.count 139 13)],[neg (.cell 138)],[pos (.count 139 12)]] ++
    prefixCells known ++ patterns.map block
def physical (known : List Nat) (patterns : List (List Nat)) : List Clause :=
  geometry 2 false ++ geometry 16 true ++ transitions ++ intervals ++ context known patterns
def source (known : List Nat) (patterns : List (List Nat)) : Std.Sat.CNF Nat :=
  ⟨(((physical known patterns).map encode).filter keep).toArray⟩

end Green17FirstZero.Region
