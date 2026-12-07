import Init

namespace Erdos132.ThirtyStarSieve

def signed : List Int := [-4,-3,-2,-1,1,2,3,4]

def ray (a : Int) : Nat := (23^((a%30).toNat))%151

def check (b q : Int) (s : Nat) : Bool :=
  (1+ray (s-b)+ray (s-q))%151 == (ray b+ray q+ray s)%151

def census : List (Int × Int × Nat) := signed.flatMap fun b =>
  signed.flatMap fun q => if b+q=0 then [] else
    ((List.range 30).filter (check b q)).map fun s => (b,q,s)

def twelve : List (Int × Int × Nat) := [(-4,2,25),(-4,3,27),(-3,-2,21),(-3,4,3),(-2,-3,21),(-2,4,5),(2,-4,25),(2,3,9),(3,-4,27),(3,2,9),(4,-3,3),(4,-2,5)]

def eight : List (Int × Int × Nat) := [(-4,2,25),(-4,3,27),(-3,4,3),(-2,4,5),(2,-4,25),(3,-4,27),(4,-3,3),(4,-2,5)]

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exact_twelve : census = twelve := by decide +kernel

theorem exact_eight : twelve.filter (fun p => decide (p.1*p.2.1<0)) = eight := by decide +kernel

theorem primitive_residue :
    (23^30)%151=1 ∧ (List.range 29).all (fun k => (23^(k+1))%151 != 1) = true := by
  decide +kernel

#print axioms exact_twelve
#print axioms exact_eight
#print axioms primitive_residue
end Erdos132.ThirtyStarSieve
