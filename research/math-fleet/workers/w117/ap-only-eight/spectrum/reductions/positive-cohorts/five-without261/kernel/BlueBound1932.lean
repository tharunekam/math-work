import CanonicalCase1932Choice101Original
import CanonicalCase1932Choice102Original
import CanonicalCase1932Choice103Original
import CanonicalCase1932Choice104Original
import CanonicalCase1932Choice105Original
import CanonicalCase1932Choice106Original
import CanonicalCase1932Choice107Original
import CanonicalCase1932Choice108Original
import CanonicalCase1932Choice109Original
import CanonicalCase1932Choice110Original
import CanonicalCase1932Choice111Original
import CanonicalCase1932Choice112Original
import CanonicalCase1932Choice113Original
import CanonicalCase1932Choice114Original

namespace W117FiveBlue1932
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

def stage1 : List (Literal Nat) := [(261,false),(263,false),(264,false),(265,false),(266,false),(268,false),(269,false),(270,false),(273,false),(274,false),(275,true),(258,false),(259,true),(246,true),(213,false),(221,true),(198,true),(260,false)]
theorem closed1 : ExcludesCube counterexampleCNF stage1 :=
  resolve stage1 GreenHitting.CanonicalCase1932Choice101.sourceGuard GreenHitting.CanonicalCase1932Choice102.sourceGuard 208
    (by decide +kernel) (by decide +kernel) GreenHitting.CanonicalCase1932Choice101.signedOriginal GreenHitting.CanonicalCase1932Choice102.signedOriginal

def stage2 : List (Literal Nat) := [(261,false),(263,false),(264,false),(265,false),(268,false),(269,false),(270,false),(273,false),(274,false),(275,true),(258,false),(259,true),(246,true),(213,false),(221,true),(198,true),(260,false)]
theorem closed2 : ExcludesCube counterexampleCNF stage2 :=
  resolve stage2 stage1 GreenHitting.CanonicalCase1932Choice103.sourceGuard 266
    (by decide +kernel) (by decide +kernel) closed1 GreenHitting.CanonicalCase1932Choice103.signedOriginal

def stage3 : List (Literal Nat) := [(261,false),(263,false),(265,false),(268,false),(269,false),(270,false),(273,false),(274,false),(275,true),(258,false),(259,true),(246,true),(213,false),(221,true),(198,true),(260,false)]
theorem closed3 : ExcludesCube counterexampleCNF stage3 :=
  resolve stage3 stage2 GreenHitting.CanonicalCase1932Choice104.sourceGuard 264
    (by decide +kernel) (by decide +kernel) closed2 GreenHitting.CanonicalCase1932Choice104.signedOriginal

def stage4 : List (Literal Nat) := [(261,false),(263,false),(265,false),(268,false),(269,false),(270,false),(273,false),(274,false),(275,true),(259,true),(246,true),(213,false),(221,true),(198,true),(260,false)]
theorem closed4 : ExcludesCube counterexampleCNF stage4 :=
  resolve stage4 stage3 GreenHitting.CanonicalCase1932Choice105.sourceGuard 258
    (by decide +kernel) (by decide +kernel) closed3 GreenHitting.CanonicalCase1932Choice105.signedOriginal

def stage5 : List (Literal Nat) := [(261,false),(263,false),(265,false),(268,false),(269,false),(270,false),(273,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed5 : ExcludesCube counterexampleCNF stage5 :=
  resolve stage5 stage4 GreenHitting.CanonicalCase1932Choice106.sourceGuard 213
    (by decide +kernel) (by decide +kernel) closed4 GreenHitting.CanonicalCase1932Choice106.signedOriginal

def stage6 : List (Literal Nat) := [(261,false),(263,false),(265,false),(268,false),(269,false),(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed6 : ExcludesCube counterexampleCNF stage6 :=
  resolve stage6 stage5 GreenHitting.CanonicalCase1932Choice107.sourceGuard 273
    (by decide +kernel) (by decide +kernel) closed5 GreenHitting.CanonicalCase1932Choice107.signedOriginal

def stage7 : List (Literal Nat) := [(261,false),(263,false),(265,false),(269,false),(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed7 : ExcludesCube counterexampleCNF stage7 :=
  resolve stage7 stage6 GreenHitting.CanonicalCase1932Choice108.sourceGuard 268
    (by decide +kernel) (by decide +kernel) closed6 GreenHitting.CanonicalCase1932Choice108.signedOriginal

def stage8 : List (Literal Nat) := [(263,false),(265,false),(269,false),(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed8 : ExcludesCube counterexampleCNF stage8 :=
  resolve stage8 stage7 GreenHitting.CanonicalCase1932Choice109.sourceGuard 261
    (by decide +kernel) (by decide +kernel) closed7 GreenHitting.CanonicalCase1932Choice109.signedOriginal

def stage9 : List (Literal Nat) := [(265,false),(269,false),(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed9 : ExcludesCube counterexampleCNF stage9 :=
  resolve stage9 stage8 GreenHitting.CanonicalCase1932Choice110.sourceGuard 263
    (by decide +kernel) (by decide +kernel) closed8 GreenHitting.CanonicalCase1932Choice110.signedOriginal

def stage10 : List (Literal Nat) := [(265,false),(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed10 : ExcludesCube counterexampleCNF stage10 :=
  resolve stage10 stage9 GreenHitting.CanonicalCase1932Choice111.sourceGuard 269
    (by decide +kernel) (by decide +kernel) closed9 GreenHitting.CanonicalCase1932Choice111.signedOriginal

def stage11 : List (Literal Nat) := [(270,false),(274,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed11 : ExcludesCube counterexampleCNF stage11 :=
  resolve stage11 stage10 GreenHitting.CanonicalCase1932Choice112.sourceGuard 265
    (by decide +kernel) (by decide +kernel) closed10 GreenHitting.CanonicalCase1932Choice112.signedOriginal

def stage12 : List (Literal Nat) := [(270,false),(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed12 : ExcludesCube counterexampleCNF stage12 :=
  resolve stage12 stage11 GreenHitting.CanonicalCase1932Choice113.sourceGuard 274
    (by decide +kernel) (by decide +kernel) closed11 GreenHitting.CanonicalCase1932Choice113.signedOriginal

def stage13 : List (Literal Nat) := [(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)]
theorem closed13 : ExcludesCube counterexampleCNF stage13 :=
  resolve stage13 stage12 GreenHitting.CanonicalCase1932Choice114.sourceGuard 270
    (by decide +kernel) (by decide +kernel) closed12 GreenHitting.CanonicalCase1932Choice114.signedOriginal

theorem blue_original : ExcludesCube counterexampleCNF [(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)] := closed13

theorem original_of_red261 (red261 : ExcludesCube counterexampleCNF [(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)]) :
    ExcludesCube counterexampleCNF [(198,true),(221,true),(246,true),(259,true),(275,true)] :=
  resolve [(198,true),(221,true),(246,true),(259,true),(275,true)] [(275,true),(259,true),(246,true),(221,true),(198,true),(260,false)] [(275,true),(259,true),(246,true),(221,true),(198,true),(260,true)] 260
    (by decide +kernel) (by decide +kernel) blue_original red261

end W117FiveBlue1932
#print axioms W117FiveBlue1932.blue_original
#print axioms W117FiveBlue1932.original_of_red261
