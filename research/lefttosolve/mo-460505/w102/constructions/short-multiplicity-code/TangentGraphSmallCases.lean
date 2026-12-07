import Init

namespace TangentGraphSmallCases

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::as =>
    let rest := subsets as
    rest ++ rest.map (a :: ·)

def vertices (n : Nat) := List.range n

def candidateBlocks (n : Nat) : List (List Nat) :=
  (subsets (vertices n)).filter fun s => 2 ≤ s.length && s.length ≤ 4

def smallOverlap (s t : List Nat) : Bool :=
  (s.filter (fun a => t.contains a)).length ≤ 1

/-- Classes use distinct sets of defective neighbors and meet pairwise in at most one. -/
def classLists : List (List Nat) → List (List (List Nat))
  | [] => [[]]
  | s::ss =>
    let others := classLists ss
    others ++ ((others.filter fun c => c.all (smallOverlap s)).map (s :: ·))

def externalDegree (blocks : List (List Nat)) (v : Nat) : Nat :=
  (blocks.map fun s => if s.contains v then 5 - s.length else 0).sum

def internalEdges (n : Nat) : List (Nat × Nat) :=
  (vertices n).flatMap fun i => ((vertices n).filter (i < ·)).map fun j => (i,j)

def internalDegree (edges : List (Nat × Nat)) (v : Nat) : Nat :=
  (edges.filter fun e => e.1 == v || e.2 == v).length

def remainingRegular (n : Nat) (blocks : List (List Nat)) : Nat :=
  72 - n - (blocks.map (fun s => 5 - s.length)).sum

def retainedClasses (n : Nat) : List (List (List Nat)) :=
  (classLists (candidateBlocks n)).filter fun c =>
    remainingRegular n c % 5 == 0 && (vertices n).all (fun v => externalDegree c v ≤ 3)

def validGraph (n : Nat) (blocks : List (List Nat)) (es : List (Nat × Nat)) : Bool :=
  let degrees := (vertices n).map fun v => externalDegree blocks v + internalDegree es v
  degrees.all (· ≤ 3) && (degrees.map (4 - ·)).sum ≤ 4

def survivingGraphs (n : Nat) : Nat :=
  ((retainedClasses n).map fun blocks =>
    ((subsets (internalEdges n)).filter (validGraph n blocks)).length).sum

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem small_candidate_counts : ((List.range 5).map (fun n => (retainedClasses n).length)) = [0,0,1,0,6] := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bounded_defect_impossible : ((List.range 5).map survivingGraphs) = [0,0,0,0,0] := by
  decide

end TangentGraphSmallCases
