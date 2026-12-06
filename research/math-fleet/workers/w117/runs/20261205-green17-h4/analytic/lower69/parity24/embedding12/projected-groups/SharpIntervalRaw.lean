import FirstWidthRaw

/-! The bare progression and prefix-counter formula for a fixed interval and a proposed red-count floor. -/
namespace Green17FirstZero.SharpInterval

def countClauses (n k : Nat) : List Clause :=
  (List.range n).flatMap fun i => (List.range k).flatMap fun j=>transition (i+1) (j+1)
def formula (n k : Nat) : List Clause :=
  geometricAt n 2 false ++ geometricAt n 16 true ++ countClauses n k ++
    [[pos .top],[neg .bot],[neg (.count n k)]]
def source (n k : Nat) : Std.Sat.CNF Nat :=
  ⟨(((formula n k).map encode).filter keep).toArray⟩

end Green17FirstZero.SharpInterval
