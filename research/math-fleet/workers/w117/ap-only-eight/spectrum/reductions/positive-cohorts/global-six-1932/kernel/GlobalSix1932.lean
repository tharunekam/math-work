import CanonicalCase1932Choice1Original
import CanonicalCase1932Choice2Original
import CanonicalCase1932Choice3Original
import CanonicalCase1932Choice4Original
import CanonicalCase1932Choice5Original
import CanonicalCase1932Choice6Original
import CanonicalCase1932Choice7Original
import CanonicalCase1932Choice8Original
import CanonicalCase1932Choice9Original
import CanonicalCase1932Choice10Original

namespace W117Six1932
open Green17Bridge Green17Bridge.Historical

private theorem resolve (g a b : List (Literal Nat)) (x : Nat)
    (ha : a.all (fun l => ((x,false)::g).contains l) = true)
    (hb : b.all (fun l => ((x,true)::g).contains l) = true)
    (badA : ExcludesCube counterexampleCNF a) (badB : ExcludesCube counterexampleCNF b) :
    ExcludesCube counterexampleCNF g := by
  intro f good matchG
  cases hx : f x with
  | false =>
    apply badA f good
    intro l hl
    have member : l ∈ (x,false)::g := by
      simpa using List.all_eq_true.mp ha l hl
    rcases List.mem_cons.mp member with rfl | hm
    · exact hx
    · exact matchG l hm
  | true =>
    apply badB f good
    intro l hl
    have member : l ∈ (x,true)::g := by
      simpa using List.all_eq_true.mp hb l hl
    rcases List.mem_cons.mp member with rfl | hm
    · exact hx
    · exact matchG l hm

def stage1 : List (Literal Nat) := [(263,false),(264,false),(265,false),(266,false),(268,false),(270,false),(273,false),(275,true),(259,true),(246,true),(213,false),(221,true),(198,true),(260,true)]
theorem closed1 : ExcludesCube counterexampleCNF stage1 :=
  resolve stage1 GreenHitting.CanonicalCase1932Choice1.sourceGuard GreenHitting.CanonicalCase1932Choice2.sourceGuard 208
    (by decide +kernel) (by decide +kernel) GreenHitting.CanonicalCase1932Choice1.signedOriginal GreenHitting.CanonicalCase1932Choice2.signedOriginal

def stage2 : List (Literal Nat) := [(263,false),(264,false),(265,false),(266,false),(268,false),(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed2 : ExcludesCube counterexampleCNF stage2 :=
  resolve stage2 stage1 GreenHitting.CanonicalCase1932Choice3.sourceGuard 213
    (by decide +kernel) (by decide +kernel) closed1 GreenHitting.CanonicalCase1932Choice3.signedOriginal

def stage3 : List (Literal Nat) := [(263,false),(265,false),(266,false),(268,false),(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed3 : ExcludesCube counterexampleCNF stage3 :=
  resolve stage3 stage2 GreenHitting.CanonicalCase1932Choice4.sourceGuard 264
    (by decide +kernel) (by decide +kernel) closed2 GreenHitting.CanonicalCase1932Choice4.signedOriginal

def stage4 : List (Literal Nat) := [(263,false),(265,false),(268,false),(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed4 : ExcludesCube counterexampleCNF stage4 :=
  resolve stage4 stage3 GreenHitting.CanonicalCase1932Choice5.sourceGuard 266
    (by decide +kernel) (by decide +kernel) closed3 GreenHitting.CanonicalCase1932Choice5.signedOriginal

def stage5 : List (Literal Nat) := [(263,false),(265,false),(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed5 : ExcludesCube counterexampleCNF stage5 :=
  resolve stage5 stage4 GreenHitting.CanonicalCase1932Choice6.sourceGuard 268
    (by decide +kernel) (by decide +kernel) closed4 GreenHitting.CanonicalCase1932Choice6.signedOriginal

def stage6 : List (Literal Nat) := [(263,false),(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed6 : ExcludesCube counterexampleCNF stage6 :=
  resolve stage6 stage5 GreenHitting.CanonicalCase1932Choice7.sourceGuard 265
    (by decide +kernel) (by decide +kernel) closed5 GreenHitting.CanonicalCase1932Choice7.signedOriginal

def stage7 : List (Literal Nat) := [(270,false),(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed7 : ExcludesCube counterexampleCNF stage7 :=
  resolve stage7 stage6 GreenHitting.CanonicalCase1932Choice8.sourceGuard 263
    (by decide +kernel) (by decide +kernel) closed6 GreenHitting.CanonicalCase1932Choice8.signedOriginal

def stage8 : List (Literal Nat) := [(273,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed8 : ExcludesCube counterexampleCNF stage8 :=
  resolve stage8 stage7 GreenHitting.CanonicalCase1932Choice9.sourceGuard 270
    (by decide +kernel) (by decide +kernel) closed7 GreenHitting.CanonicalCase1932Choice9.signedOriginal

def stage9 : List (Literal Nat) := [(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]
theorem closed9 : ExcludesCube counterexampleCNF stage9 :=
  resolve stage9 stage8 GreenHitting.CanonicalCase1932Choice10.sourceGuard 273
    (by decide +kernel) (by decide +kernel) closed8 GreenHitting.CanonicalCase1932Choice10.signedOriginal

theorem original : ExcludesCube counterexampleCNF [(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)] := closed9

end W117Six1932
#print axioms W117Six1932.original
