/- SPDX-License-Identifier: Apache-2.0
New physical geometries with the same valid chronological owner-mask tape.
The interval maximum construction is independently checked by rfl.
-/
import W19PrefixGraft
import W19ClockWordPhases
namespace W19MaskGeometryBatch2
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19AlignedPhysicalTrees W19GapSchedule
set_option maxHeartbeats 2000000
private def ks : List Key := [(.a,.both),(.b,.both),(.c,.both),(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.second),(.c,.second),(.b,.both),(.c,.both),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.first),(.a,.second),(.c,.first),(.a,.both)]
namespace p11131233213
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[.second]⟩,[⟨.both,[.first]⟩,⟨.first,[]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[]⟩,⟨⟨.second,[.both]⟩,[⟨.both,[.first]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.both,[.second]⟩]⟩,⟨⟨.both,[]⟩,[⟨.first,[.first]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,1,2] [3,3,2,1,3] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11131233213
namespace p11131233223
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[.second]⟩,[⟨.both,[.first]⟩,⟨.first,[]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[]⟩,⟨⟨.second,[.both]⟩,[⟨.both,[]⟩,⟨.first,[]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.both,[]⟩,⟨.second,[]⟩]⟩,⟨⟨.both,[]⟩,[⟨.first,[]⟩,⟨.first,[]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,1,2] [3,3,2,2,3] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11131233223
namespace p11132132112
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[⟨.second,[]⟩,⟨.both,[.both,.first]⟩,⟨.first,[]⟩]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both,.second]⟩,⟨.both,[.first,.first]⟩,⟨.first,[]⟩]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,1] [3,2,1,1,2] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132132112
namespace p11132132121
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[⟨.second,[]⟩,⟨.both,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.second,[.both,.first]⟩,⟨.first,[.first]⟩]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,1] [3,2,1,2,1] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132132121
namespace p11132132122
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[⟨.second,[]⟩,⟨.both,[.both]⟩,⟨.first,[]⟩,⟨.first,[]⟩]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.second,[]⟩,⟨.both,[.first]⟩,⟨.first,[]⟩,⟨.first,[]⟩]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,1] [3,2,1,2,2] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132132122
namespace p11132133113
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.both,[.both,.first]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[]⟩,⟨⟨.second,[.both,.second]⟩,[]⟩,⟨⟨.both,[.first,.first]⟩,[]⟩,⟨⟨.first,[]⟩,[]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,1] [3,3,1,1,3] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132133113
namespace p11132133123
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.both,[.both]⟩,⟨.first,[]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[]⟩,⟨⟨.second,[.both]⟩,[⟨.second,[]⟩]⟩,⟨⟨.both,[.first]⟩,[⟨.first,[]⟩]⟩,⟨⟨.first,[]⟩,[]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,1] [3,3,1,2,3] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132133123
namespace p11132232212
private def a : Tree := [⟨⟨.both,[.both,.both,.both]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[]⟩,⟨.both,[]⟩,⟨.first,[]⟩,⟨.first,[]⟩]⟩]
private def b : Tree := [⟨⟨.both,[.second,.second,.second]⟩,[]⟩,⟨⟨.first,[]⟩,[⟨.second,[]⟩,⟨.both,[]⟩,⟨.both,[.first]⟩,⟨.first,[]⟩]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[]⟩,[⟨.second,[]⟩,⟨.both,[.second]⟩,⟨.both,[]⟩,⟨.first,[.first]⟩,⟨.first,[]⟩]⟩]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem certified : W19PrefixGraft.Certified [1,1,1,3,2,2] [3,2,2,1,2] :=
  ⟨a,b,c,ks,rfl,rfl,rfl,rfl,rfl,rfl,ord⟩
end p11132232212
end W19MaskGeometryBatch2
