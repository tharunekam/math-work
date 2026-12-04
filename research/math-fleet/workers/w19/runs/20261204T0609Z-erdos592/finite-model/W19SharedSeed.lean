/- SPDX-License-Identifier: Apache-2.0
Exact physical control and legal turns for the original finite 12321/1111
seed, its once-prefixed 112321/11111 version and the one-right-gap
perturbation 12321/3111. The latter two permit arbitrary unit-prefix extension.
-/
import W19UnitPrefixGraft
import W19ClockWordPhases
import W19AnalyticCover
namespace W19SharedSeed
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19GapSchedule
  W19ExactChoices W19ExactWord W19AlignedPhysicalTrees
abbrev X : List ℕ := [1,2,3,2,1]
abbrev flatY : List ℕ := [1,1,1,1]
abbrev nearY : List ℕ := [3,1,1,1]

private def flatA : Tree := [⟨⟨.both,[.both]⟩,[⟨.both,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def flatB : Tree := [⟨⟨.second,[.second]⟩,[⟨.second,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.both,[.first,.both,.first,.first]⟩]⟩]
private def flatC : Tree := [⟨⟨.second,[.second,.second,.both,.both,.first,.first,.first]⟩,[]⟩]
private def flatKeys : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.both),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.first),(.a,.second),(.c,.first),(.a,.both)]
private theorem flatOrder : Ordered (initialWorld flatA flatB flatC) flatKeys := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o;cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
private theorem flatProfiles :
    actual false flatA=(true,X) ∧ actual true flatA=(true,X) ∧
    actual false flatB=(true,flatY) ∧ actual true flatB=(true,X) ∧
    actual false flatC=(true,flatY) ∧ actual true flatC=(true,flatY) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def nearA : Tree := [⟨⟨.both,[.both]⟩,[⟨.both,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def nearB : Tree := [⟨⟨.both,[.second]⟩,[⟨.second,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.both,[.both,.first,.first]⟩]⟩]
private def nearC : Tree := [⟨⟨.both,[]⟩,[]⟩,⟨⟨.second,[.second,.both,.both,.first,.first]⟩,[]⟩]
private def nearKeys : List Key := [(.a,.both),(.b,.both),(.c,.both),(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.both),(.a,.both),(.c,.both),(.b,.both),(.a,.second),(.c,.first),(.a,.second),(.c,.first),(.a,.both)]
private theorem nearOrder : Ordered (initialWorld nearA nearB nearC) nearKeys := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o;cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
private theorem nearProfiles :
    actual false nearA=(true,X) ∧ actual true nearA=(true,X) ∧
    actual false nearB=(true,nearY) ∧ actual true nearB=(true,X) ∧
    actual false nearC=(true,nearY) ∧ actual true nearC=(true,nearY) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem original (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,flatY)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,d,e,f⟩ := flatProfiles
  exact W19GapSchedule.triangle g flatA flatB flatC _ _ _ hl hr a b c d e f flatOrder floor win

theorem seedOutside : W19AnalyticCover.recognizes [.one,.two,.three,.two,.one] [.three,.one,.one,.one]=false := rfl

theorem familyCertificate (n : ℕ) :
    W19PrefixGraft.Certified (List.replicate n 1++X) (List.replicate n 1++nearY) := by
  obtain ⟨a,b,c,d,e,f⟩ := nearProfiles
  exact W19UnitPrefixGraft.graft n nearA nearB nearC rfl rfl rfl a b c d e f nearOrder

theorem familyTriangle (g : Family) (n : ℕ)
    (hl : g.leftRecord=architectRecord (true,List.replicate n 1++X))
    (hr : g.rightRecord=architectRecord (true,List.replicate n 1++nearY)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,a,b,c,d,e,f,order⟩ := familyCertificate n
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f order floor win
private def plusA : Tree := [⟨⟨.both,[.first,.both,.second]⟩,[⟨.both,[]⟩]⟩,⟨⟨.both,[]⟩,[⟨.both,[.both]⟩]⟩]
private def plusB : Tree := [⟨⟨.both,[.first,.both,.first,.both,.first]⟩,[⟨.second,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.second,[.second]⟩]⟩]
private def plusC : Tree := [⟨⟨.both,[.first,.first,.both,.first,.both,.second,.second,.second]⟩,[]⟩]
private def plusKeys : List Key := [(.a,.both),(.b,.both),(.c,.both),(.a,.first),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.first),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second)]
private theorem plusOrder : Ordered (initialWorld plusA plusB plusC) plusKeys := by
  apply W19MaskWord.ordered _ _ _ _ [] [] rfl rfl rfl
  · intro o;cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
private theorem plusProfiles :
    actual false plusA=(true,1::X) ∧ actual true plusA=(true,1::X) ∧
    actual false plusB=(true,1::flatY) ∧ actual true plusB=(true,1::X) ∧
    actual false plusC=(true,1::flatY) ∧ actual true plusC=(true,1::flatY) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem flatFamilyCertificate (n : ℕ) :
    W19PrefixGraft.Certified (List.replicate n 1++X) (List.replicate n 1++flatY) := by
  cases n with
  | zero =>
    obtain ⟨a,b,c,d,e,f⟩ := flatProfiles
    exact ⟨flatA,flatB,flatC,flatKeys,a,b,c,d,e,f,flatOrder⟩
  | succ n =>
    obtain ⟨a,b,c,d,e,f⟩ := plusProfiles
    have grown := W19UnitPrefixGraft.graft n plusA plusB plusC rfl rfl rfl a b c d e f plusOrder
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using grown

theorem flatFamilyTriangle (g : Family) (n : ℕ)
    (hl : g.leftRecord=architectRecord (true,List.replicate n 1++X))
    (hr : g.rightRecord=architectRecord (true,List.replicate n 1++flatY)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,a,b,c,d,e,f,order⟩ := flatFamilyCertificate n
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f order floor win

end W19SharedSeed
