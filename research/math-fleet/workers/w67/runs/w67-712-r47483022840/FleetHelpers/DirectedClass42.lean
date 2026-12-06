import FleetHelpers.DirectedRowCensus

namespace FleetHelpers.DirectedClass42
open FleetHelpers.DirectedRowCensus
set_option maxRecDepth 200000
set_option maxHeartbeats 0
abbrev V := Fin 13

def links : List (List Nat) := [[0,7040,5088,5104,5032,4956,5036,3166,3198,3198,4992,4994,3198],[7040,0,5088,5104,7080,4956,7084,1117,1149,5245,7040,1105,1661],[5088,5088,0,4656,4968,3227,3091,7971,7827,3483,5088,5088,3483],[5104,5104,4656,0,3143,3207,3091,7971,7811,3463,5104,5104,3463],[5032,7080,4968,3143,0,3271,4908,7971,3271,3271,5032,5034,3271],[4956,4956,3227,3207,3271,0,3219,4956,7811,3459,4956,4956,3459],[5036,7084,3091,3091,4908,3219,0,7971,7827,3475,5036,5038,3475],[3166,1117,7971,7971,7971,4956,7971,0,124,4220,2143,1117,636],[3198,1149,7827,7811,3271,7811,7827,124,0,4204,2175,1149,620],[3198,5245,3483,3463,3271,3459,3475,4220,4204,0,2175,5245,2434],[4992,7040,5088,5104,5032,4956,5036,2143,2175,2175,0,4994,2175],[4994,1105,5088,5104,5034,4956,5038,1117,1149,5245,4994,0,1661],[3198,1661,3483,3463,3271,3459,3475,636,620,2434,2175,1661,0]]
def ordinary (i j k : V) : Bool := ((links.getD i.val []).getD j.val 0).testBit k.val
def order : List V := [3,4,5,6,2,7,8,9,12,1,11,0,10]
def cap (i : V) : ℕ := ([6,6,10,10,10,10,10,6,6,6,6,6,6] : List ℕ).getD i.val 0
def options : List (List (Finset V)) := [
  [{1,2,3,10},{1,2,4,10},{1,4,6,10},{2,3,10,11},{2,4,10,11},{4,6,10,11},{7,8,9,12}],
  [{0,2,3,10},{0,2,4,10},{0,4,6,10},{7,8,9,11},{7,8,11,12}],
  [{0,1,3,10,11},{0,1,4,10,11}],
  [{0,1,2,10,11}],
  [{3,5,8,9,12}],
  [{0,1,7,10,11}],
  [{2,3,5,9,12}],
  [{2,3,4,6},{1,8,9,11},{1,8,11,12}],
  [{2,3,5,6},{1,7,9,11},{1,7,11,12}],
  [{1,7,8,11},{3,4,5,12},{2,5,6,12},{3,5,6,12}],
  [{0,1,2,3},{0,1,2,4},{0,1,4,6},{0,2,3,11},{0,2,4,11},{0,4,6,11},{7,8,9,12}],
  [{1,7,8,9},{0,2,3,10},{0,2,4,10},{0,4,6,10},{1,7,8,12}],
  [{3,4,5,9},{2,5,6,9},{3,5,6,9},{1,7,8,11}]]
def dom (i : V) : List (Finset V) := options.getD i.val []
def accepted : List (Finset V) := [{0,1,2,10,11},{3,5,8,9,12},{0,1,7,10,11},{2,3,5,9,12},{0,1,4,10,11},{2,3,4,6},{2,3,5,6},{1,7,8,11},{1,7,8,11},{0,4,6,10},{0,4,6,10},{7,8,9,12},{7,8,9,12}]
def witness (i : V) : Finset V := ([{7,8,9,12},{0,4,6,10},{0,1,4,10,11},{0,1,2,10,11},{3,5,8,9,12},{0,1,7,10,11},{2,3,5,9,12},{2,3,4,6},{2,3,5,6},{1,7,8,11},{7,8,9,12},{0,4,6,10},{1,7,8,11}] : List (Finset V)).getD i.val ∅
def pivot (_ : List V) (_ : Domains V) : Option (V×V) := none

theorem order_complete (i : V) : i∈order := by fin_cases i <;> decide +kernel
theorem budget : capSum order cap ≤ 97+1 := by decide +kernel
theorem local_checked (i : V) :
    (independentRows (ordinary i) (order.filter (fun j=>decide (j≠i)))).all
      (fun s=>decide (forks s≤cap i ∧ (cap i≤forks s+1 → s∈dom i)))=true := by
  fin_cases i <;> decide +kernel

theorem global_checked :
    (enumerate pivot 0 order dom 97).all
      (fun s=>decide (s∈([accepted] : List (List (Finset V)))))=true := by decide +kernel

/-- Any admissible 97-fork orientation of this ordinary class is the unique
listed orientation in the chosen source order. -/
theorem complete (r : V→Finset V) (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → ordinary i j k=false)
    (enough : 97≤score order r) : order.map r=accepted := by
  simpa using certified_ordinary order ordinary order_complete dom cap 97 1 budget
    local_checked pivot 0 [accepted] global_checked r asym free enough

theorem witness_valid :
    (∀ i j : V,j∈witness i → i∉witness j) ∧
    (∀ i j k : V,j∈witness i → k∈witness i → ordinary i j k=false) ∧
    score order witness=98 ∧ order.map witness=accepted := by decide +kernel

end FleetHelpers.DirectedClass42
