prelude
import Init.Data.Int.Order
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Bool

namespace Rule30ParityDegree

def vote (center neighbor : Bool) : Int := if center=neighbor then 1 else -1

def deviation (center : Bool) : List Bool → Int
  | [] => 0
  | y::ys => vote center y + deviation center ys

def disagrees (center : Bool) : List Bool → Nat
  | [] => 0
  | y::ys => (if center=y then 0 else 1)+disagrees center ys

private theorem vote_shift (a b h k : Bool) :
    vote (a ^^ h) (b ^^ k) = (if h=k then vote a b else -vote a b) := by
  cases a <;> cases b <;> cases h <;> cases k <;> rfl

/-- A bit shared by all the neighboring sites may differ from the center's added bit. -/
theorem shifted (a h k : Bool) (ys : List Bool) :
    deviation (a ^^ h) (ys.map (fun b => b ^^ k)) =
      (if h=k then deviation a ys else -deviation a ys) := by
  induction ys with
  | nil => cases h <;> cases k <;> rfl
  | cons y ys ih =>
    simp only [List.map_cons,deviation,vote_shift,ih]
    split <;> simp_all only [Int.neg_add]

theorem degree_formula (a : Bool) (ys : List Bool) :
    deviation a ys=(ys.length:Int)-2*(disagrees a ys:Int) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [deviation,disagrees,List.length_cons,Int.natCast_succ,Int.natCast_add,Int.mul_add,ih,vote]
    cases a <;> cases y <;> simp <;> omega

/-- Absolute deviation of flip degree from half the number of tested directions is preserved. -/
theorem degree_error (a h k : Bool) (ys : List Bool) :
    ((ys.length:Int)-2*(disagrees (a ^^ h) (ys.map (fun b => b ^^ k)):Int)).natAbs =
    ((ys.length:Int)-2*(disagrees a ys:Int)).natAbs := by
  have s:=shifted a h k ys
  rw [degree_formula,degree_formula,List.length_map] at s
  rw [s]
  split
  · rfl
  · exact Int.natAbs_neg _

end Rule30ParityDegree
#print axioms Rule30ParityDegree.shifted
#print axioms Rule30ParityDegree.degree_formula
#print axioms Rule30ParityDegree.degree_error
