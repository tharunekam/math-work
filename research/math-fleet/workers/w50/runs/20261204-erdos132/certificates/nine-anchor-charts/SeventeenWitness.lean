import Init

namespace Erdos132.SeventeenWitness

abbrev Site := Int × Int

def sites : List Site := [(0,0),(1,0),(0,1),(1,2),(0,-2),(-1,-1),(1,-1),(2,1),(-1,0),(3,2),(2,2),(3,1),(2,-1)]

def squared (u v : Site) : Int :=
  let a := u.1-v.1
  let b := u.2-v.2
  a^2-a*b+b^2

def allEdges : List Site → List Int
  | [] => []
  | p::ps => ps.map (squared p) ++ allEdges ps

def counts (r : List Site) : List Nat := ([1,3,4,9,7,13,12] : List Int).map (allEdges r).count

theorem sites_different : sites.Nodup := by decide +kernel

theorem frequency : counts sites=[17,17,11,7,16,6,4] := by decide +kernel

theorem every_distance : (allEdges sites).all (fun q => ([1,3,4,9,7,13,12] : List Int).contains q)=true := by
  decide +kernel

theorem base_avoids_twelve : (allEdges (sites.take 9)).count 12=0 := by decide +kernel

theorem distinguished_partners :
    ((sites.drop 9).map fun x => ((List.range 9).filter fun i => squared x ((sites.take 9).getD i default)==12)) =
      [[8],[4],[5],[2]] := by decide +kernel

end Erdos132.SeventeenWitness
#print axioms Erdos132.SeventeenWitness.frequency
#print axioms Erdos132.SeventeenWitness.every_distance
#print axioms Erdos132.SeventeenWitness.distinguished_partners
