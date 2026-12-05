module
prelude
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.RestrictedSignedSharp

def row : List Nat := [0,1,4,10,15,17]

def distinctPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ distinctPairs xs

def pairSums : List Nat → List Nat
  | [] => []
  | x::xs => (x::xs).map (fun y => x+y) ++ pairSums xs

def properSums : List Nat → List Nat
  | [] => []
  | x::xs => (distinctPairs xs).map (fun p => x+p.1+p.2) ++ properSums xs

def signedCompletions (xs : List Nat) (d : Int) : List (Nat × (Nat × Nat)) :=
  xs.flatMap fun b => ((distinctPairs xs).filter fun p =>
    decide (b≠p.1 ∧ b≠p.2 ∧ (b:Int)-p.1-p.2=d)).map (fun p => (b,p))

/-- All unordered pair sums including diagonal pairs and all sums of
three distinct sites are unique in the six-site sharpness example. -/
theorem uniqueness : (pairSums row).Nodup ∧ (properSums row).Nodup := by decide

/-- At the same time there are three unordered signed completions. -/
theorem fibre :
    signedCompletions row (-11) = [(0,1,10),(4,0,15),(10,4,17)] := by decide

/-- A fully explicit collision that uses a repeated summand. -/
theorem repeated_collision :
    (0:Nat)+0+15 = 1+4+10 ∧
      0∈row ∧ 1∈row ∧ 4∈row ∧ 10∈row ∧ 15∈row := by decide

end Erdos41.RestrictedSignedSharp

#print axioms Erdos41.RestrictedSignedSharp.uniqueness
#print axioms Erdos41.RestrictedSignedSharp.fibre
#print axioms Erdos41.RestrictedSignedSharp.repeated_collision
