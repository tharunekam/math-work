/- SPDX-License-Identifier: Apache-2.0
Independent physical gap reassignment of verified mask schedules. The
three owners retain precisely the original leaf masks and chronology.
Each new seed supports every common prefix via asymmetric grafting.
-/
import W19AsymmetricGraft
namespace W19RegeometrySeeds1
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19AlignedPhysicalTrees W19GapSchedule W19AsymmetricGraft
set_option maxHeartbeats 2000000
namespace p1232r322
private def a : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩]
private def b : Tree := [⟨⟨.second,[]⟩,[⟨.second,[]⟩]⟩,⟨⟨.first,[]⟩,[⟨.both,[]⟩,⟨.both,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[]⟩,[⟨.both,[]⟩,⟨.first,[]⟩,⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.both),(.a,.both)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[1,2,3,2]) (P.map val++[3,2,2]) :=
  W19AsymmetricGraft.extend P .one .one .three a b c
    (L:=[2,3,2]) (R:=[2,2]) (u:=1) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p1232r322
namespace p2132r312
private def a : Tree := [⟨⟨.both,[.both]⟩,[]⟩,⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩]
private def b : Tree := [⟨⟨.second,[.second]⟩,[]⟩,⟨⟨.first,[.both]⟩,[⟨.both,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[.both,.first]⟩,[⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.both),(.a,.both)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,1,3,2]) (P.map val++[3,1,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[1,3,2]) (R:=[1,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2132r312
namespace p2132r322
private def a : Tree := [⟨⟨.both,[.both]⟩,[]⟩,⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩]
private def b : Tree := [⟨⟨.second,[.second]⟩,[]⟩,⟨⟨.first,[]⟩,[⟨.both,[]⟩,⟨.both,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[]⟩,[⟨.both,[]⟩,⟨.first,[]⟩,⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.both),(.a,.both)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,1,3,2]) (P.map val++[3,2,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[1,3,2]) (R:=[2,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2132r322
namespace p2231r312
private def a : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.second,[.both,.first]⟩,[]⟩]
private def b : Tree := [⟨⟨.second,[]⟩,[⟨.second,[]⟩]⟩,⟨⟨.first,[.both,.second]⟩,[⟨.first,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[.both,.first]⟩,[⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.both),(.a,.both),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first] [.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,2,3,1]) (P.map val++[3,1,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[2,3,1]) (R:=[1,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2231r312
namespace p2231r322
private def a : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.second,[.both,.first]⟩,[]⟩]
private def b : Tree := [⟨⟨.second,[]⟩,[⟨.second,[]⟩]⟩,⟨⟨.first,[]⟩,[⟨.both,[.second]⟩,⟨.first,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[]⟩,[⟨.both,[]⟩,⟨.first,[]⟩,⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.both),(.a,.both),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [.first] [.first] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,2,3,1]) (P.map val++[3,2,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[2,3,1]) (R:=[2,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2231r322
namespace p2232r312
private def a : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩]
private def b : Tree := [⟨⟨.second,[]⟩,[⟨.second,[]⟩]⟩,⟨⟨.first,[.both]⟩,[⟨.both,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[.both,.first]⟩,[⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.both),(.a,.both)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,2,3,2]) (P.map val++[3,1,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[2,3,2]) (R:=[1,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2232r312
namespace p2232r322
private def a : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩]
private def b : Tree := [⟨⟨.second,[]⟩,[⟨.second,[]⟩]⟩,⟨⟨.first,[]⟩,[⟨.both,[]⟩,⟨.both,[]⟩]⟩]
private def c : Tree := [⟨⟨.second,[]⟩,[⟨.both,[]⟩,⟨.first,[]⟩,⟨.both,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.both),(.a,.both)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,2,3,2]) (P.map val++[3,2,2]) :=
  W19AsymmetricGraft.extend P .two .two .three a b c
    (L:=[2,3,2]) (R:=[2,2]) (u:=2) (v:=3) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2232r322
end W19RegeometrySeeds1
