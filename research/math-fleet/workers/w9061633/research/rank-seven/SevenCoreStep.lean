import SevenEnumerate

namespace E19Seven

def successors (options : List Nat) (q : Nat) (qs : List Nat) : List (Nat × List Nat) :=
  options.filterMap fun r => if eligible pairCells q r qs then some (r,rest pairCells r qs) else none

private theorem fold_successors (options : List Nat) (q : Nat) (qs : List Nat)
    (tail : List Nat → List (List Nat)) :
    (options.flatMap fun r => if eligible pairCells q r qs then
      (tail (rest pairCells r qs)).map (r::·) else []) =
    (successors options q qs).flatMap (fun p => (tail p.2).map (p.1::·)) := by
  induction options with
  | nil => rfl
  | cons a as ih =>
    by_cases h : eligible pairCells q a qs=true <;>
      simp [List.flatMap_cons,successors,h,ih,Function.comp_def]

theorem expose_step (n q : Nat) (qs : List Nat) :
    partitions highSites pairCells (n+1) (q::qs) =
      (successors highSites q (q::qs)).flatMap
        (fun p => (partitions highSites pairCells n p.2).map (p.1::·)) := by
  exact fold_successors highSites q (q::qs) (partitions highSites pairCells n)

end E19Seven
#print axioms E19Seven.expose_step
