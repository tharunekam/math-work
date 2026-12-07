import Init

namespace Erdos132.ElevenSharpCounts

def sites : List (Int × Int) := [(0,0),(1,0),(2,0),(-1,1),(1,1),(2,1),(-1,2),(0,2),(1,2),(-1,3),(0,3)]

def squared (p q : Int × Int) : Int :=
  let x := p.1-q.1
  let y := p.2-q.2
  x*x+x*y+y*y

def lengths : List Int := (List.range 11).flatMap fun i =>
  ((List.range 11).filter (fun j => decide (i<j))).map fun j =>
    squared (sites[i]?.getD (0,0)) (sites[j]?.getD (0,0))

def palette : List Int := [1,3,4,7,9]

theorem distinct_sites : sites.Nodup ∧ sites.length=11 := by decide
theorem all_pairs : lengths.length=55 ∧ lengths.all (fun d => decide (d∈palette))=true := by decide
theorem histogram : palette.map lengths.count=[18,12,10,12,3] := by decide
theorem rare_squared : palette.filter (fun d => decide (0<lengths.count d ∧ lengths.count d≤11))=[4,9] := by decide

end Erdos132.ElevenSharpCounts
#print axioms Erdos132.ElevenSharpCounts.distinct_sites
#print axioms Erdos132.ElevenSharpCounts.all_pairs
#print axioms Erdos132.ElevenSharpCounts.histogram
#print axioms Erdos132.ElevenSharpCounts.rare_squared
