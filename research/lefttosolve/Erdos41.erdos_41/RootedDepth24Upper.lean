module
prelude
public import Rooted20To22Upper
@[expose] public section

namespace Erdos41.RootedDepth24Upper

def row : List Nat := Rooted20To22Upper.fixedPrefix ++ [2704,3946,5679,6880,8854,9926,11718,13374,15590,18107]

theorem attained : Rooted20To22Upper.Attains row 24 18107 13824 24 := by
  exact ⟨by decide,by decide,by decide,SortedTripleMask.b3_of_pass row (by decide +kernel),
    by decide,by decide,by decide,by decide⟩

end Erdos41.RootedDepth24Upper
#print axioms Erdos41.RootedDepth24Upper.attained
