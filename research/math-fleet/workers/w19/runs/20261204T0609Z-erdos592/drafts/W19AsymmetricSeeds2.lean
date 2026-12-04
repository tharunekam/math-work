/- SPDX-License-Identifier: Apache-2.0
Finite seed geometries, each extending to an arbitrary common prefix.
-/
import W19AsymmetricGraft
namespace W19AsymmetricSeeds2
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19AlignedPhysicalTrees W19GapSchedule W19AsymmetricGraft
set_option maxHeartbeats 2000000
namespace p2321r223
private def a : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.both,[]⟩,[⟨.both,[.both]⟩]⟩]
private def b : Tree := [⟨⟨.both,[]⟩,[⟨.first,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.both,[.second]⟩]⟩]
private def c : Tree := [⟨⟨.first,[]⟩,[⟨.both,[]⟩,⟨.second,[]⟩]⟩,⟨⟨.both,[]⟩,[]⟩]
private def ks : List Key := [(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.second),(.c,.second),(.b,.both),(.c,.both),(.a,.both),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,3,2,1]) (P.map val++[2,2,3]) :=
  W19AsymmetricGraft.extend P .two .two .two a b c
    (L:=[3,2,1]) (R:=[2,3]) (u:=2) (v:=2) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p2321r223
namespace p231r22
private def a : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.both,[.both]⟩,[]⟩]
private def b : Tree := [⟨⟨.both,[]⟩,[⟨.first,[]⟩]⟩,⟨⟨.second,[.second]⟩,[]⟩]
private def c : Tree := [⟨⟨.first,[]⟩,[⟨.both,[]⟩,⟨.second,[]⟩]⟩]
private def ks : List Key := [(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.second),(.c,.second),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[2,3,1]) (P.map val++[2,2]) :=
  W19AsymmetricGraft.extend P .two .two .two a b c
    (L:=[3,1]) (R:=[2]) (u:=2) (v:=2) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p231r22
namespace p1311r113
private def a : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.first,[.both,.second,.both]⟩,[]⟩]
private def b : Tree := [⟨⟨.both,[.first]⟩,[]⟩,⟨⟨.second,[.both,.second]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[.both]⟩,[]⟩,⟨⟨.both,[]⟩,[]⟩]
private def ks : List Key := [(.a,.both),(.b,.both),(.c,.both),(.a,.first),(.b,.first),(.a,.both),(.b,.second),(.c,.both),(.b,.both),(.a,.second),(.c,.both),(.a,.both),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[1,3,1,1]) (P.map val++[1,1,3]) :=
  W19AsymmetricGraft.extend P .one .one .one a b c
    (L:=[3,1,1]) (R:=[1,3]) (u:=1) (v:=1) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p1311r113
namespace p1311r123
private def a : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.first,[.both,.second,.both]⟩,[]⟩]
private def b : Tree := [⟨⟨.both,[]⟩,[⟨.first,[]⟩]⟩,⟨⟨.second,[.both,.second]⟩,[]⟩]
private def c : Tree := [⟨⟨.both,[]⟩,[⟨.both,[]⟩]⟩,⟨⟨.both,[]⟩,[]⟩]
private def ks : List Key := [(.a,.both),(.b,.both),(.c,.both),(.a,.first),(.b,.first),(.a,.both),(.b,.second),(.c,.both),(.b,.both),(.a,.second),(.c,.both),(.a,.both),(.b,.second)]
private theorem ord : Ordered (initialWorld a b c) ks := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o; cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
theorem family (P : List Height) :
    W19PrefixGraft.Certified (P.map val++[1,3,1,1]) (P.map val++[1,2,3]) :=
  W19AsymmetricGraft.extend P .one .one .one a b c
    (L:=[3,1,1]) (R:=[2,3]) (u:=1) (v:=1) (ks:=ks)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl ord
end p1311r123
end W19AsymmetricSeeds2
