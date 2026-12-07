import Init
namespace Erdos132.NineDyadicSharpData

abbrev Coeff := Int × Int
abbrev Site := Coeff × Coeff

/-- Twice each Cartesian coordinate in the basis (1, sqrt 3). -/
def coordinates : Array Site := #[
  ((0,0),(0,0)), ((2,0),(0,0)), ((8,0),(0,0)),
  ((-1,0),(0,1)), ((-4,0),(0,4)), ((1,0),(0,1)), ((4,0),(0,4)),
  ((0,2),(2,0)), ((0,0),(4,0))]

def subtract (a b : Coeff) : Coeff := (a.1-b.1,a.2-b.2)
def square (a : Coeff) : Coeff := (a.1^2 + 3*a.2^2, 2*a.1*a.2)
def add (a b : Coeff) : Coeff := (a.1+b.1,a.2+b.2)

def signature (i j : Fin 9) : Coeff :=
  let u := coordinates[i.val]!
  let v := coordinates[j.val]!
  add (square (subtract u.1 v.1)) (square (subtract u.2 v.2))

def edgeValues : List Coeff :=
  (List.finRange 9).flatMap fun j =>
    ((List.finRange 9).filter fun i => decide (i<j)).map fun i => signature i j

def lower : Coeff := (20,-8)
def upper : Coeff := (80,-32)
def rationalValues : List Int := [4,12,16,20,36,52,64,80,84,192]

def countOn (select : Fin 9 → Fin 9 → Bool) : Nat :=
  ((List.finRange 9).map fun j =>
    (List.finRange 9).countP (fun i => decide (i<j) && select i j)).sum

theorem selected_counts :
    countOn (fun i j => decide (signature i j=lower))=4 ∧
    countOn (fun i j => decide (signature i j=upper))=4 := by decide

theorem all_pairs : ∀ i j : Fin 9, i≠j →
    ((signature i j).2=0 ∧ 0<(signature i j).1) ∨
    signature i j=lower ∨ signature i j=upper := by decide

theorem lower_count : edgeValues.count lower = 4 := by decide
theorem upper_count : edgeValues.count upper = 4 := by decide

theorem census :
    edgeValues.length = 36 ∧
    rationalValues.map (fun z => edgeValues.count (z,0)) =
      [5,1,3,2,3,4,5,2,2,1] ∧
    edgeValues.count lower=4 ∧ edgeValues.count upper=4 := by decide

end Erdos132.NineDyadicSharpData
#print axioms Erdos132.NineDyadicSharpData.selected_counts
#print axioms Erdos132.NineDyadicSharpData.all_pairs
#print axioms Erdos132.NineDyadicSharpData.lower_count
#print axioms Erdos132.NineDyadicSharpData.upper_count
#print axioms Erdos132.NineDyadicSharpData.census
