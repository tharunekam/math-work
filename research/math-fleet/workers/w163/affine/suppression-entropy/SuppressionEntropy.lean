import Lean

namespace W163SuppressionEntropy

def bx (a b : Bool) : Bool := if a then !b else b
def tri (a b c : Bool) : Bool := bx (bx a b) c

-- For a labelled K4, any fourth face parity is determined by the other three.
theorem fourth_face (ab ac ad bc bd cd : Bool) :
    tri bc bd cd = tri (tri ab ac bc) (tri ab ad bd) (tri ac ad cd) := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;> rfl

theorem fourth_of_three (t : Bool) : tri t t t = t := by
  cases t <;> rfl

theorem switch_triangle (ab ac bc a b c : Bool) :
    tri (bx (bx ab a) b) (bx (bx ac a) c) (bx (bx bc b) c) = tri ab ac bc := by
  cases ab <;> cases ac <;> cases bc <;> cases a <;> cases b <;> cases c <;> rfl

def triples : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def allowed (t : Bool) (z : Bool × Bool × Bool) : Bool :=
  !(z.1 == t && z.2.1 == t && z.2.2 == t)

theorem local_allowed_count (t : Bool) :
    (triples.filter (allowed t)).length = 7 := by
  cases t <;> decide

-- Arithmetic checks of the signed rank histograms printed by the independent
-- GF(2) audit. These do not themselves certify the histogram derivation.
def hist0 : List Int :=
  [1,0,0,-14,0,0,91,0,0,-364,0,56,945,0,-840,-1114,1176,987,-1169,126,168,-49]
def hist1 : List Int :=
  [1,0,0,-14,0,0,91,0,0,-364,0,24,945,0,-424,-1154,408,727,-57,-306,140,-38]
def weights : List Int :=
  [2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,
   512,256,128,64,32,16,8,4,2,1]
def histCount (h : List Int) : Int :=
  (List.zipWith (fun a b => a * b) h weights).sum

theorem local_compatible_arithmetic : histCount hist0 = 325311 := by decide
theorem local_incompatible_arithmetic : histCount hist1 = 321618 := by decide

end W163SuppressionEntropy

#print axioms W163SuppressionEntropy.fourth_face
#print axioms W163SuppressionEntropy.fourth_of_three
#print axioms W163SuppressionEntropy.switch_triangle
#print axioms W163SuppressionEntropy.local_allowed_count
#print axioms W163SuppressionEntropy.local_compatible_arithmetic
#print axioms W163SuppressionEntropy.local_incompatible_arithmetic
