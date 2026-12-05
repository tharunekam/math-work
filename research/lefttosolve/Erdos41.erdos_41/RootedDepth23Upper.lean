module
prelude
public import Rooted20To22Upper
@[expose] public section

namespace Erdos41.RootedDepth23Upper

def row : List Nat := Rooted20To22Upper.fixedPrefix ++ [3330,4823,5938,6570,8562,9804,10986,13198,15325]

theorem attained : Rooted20To22Upper.Attains row 23 15325 12167 23 := by
  exact ⟨by decide,by decide,by decide,SortedTripleMask.b3_of_pass row (by decide +kernel),
    by decide,by decide,by decide,by decide⟩

end Erdos41.RootedDepth23Upper
#print axioms Erdos41.RootedDepth23Upper.attained
