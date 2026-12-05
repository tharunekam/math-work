import FleetHelpers.NineColourRigid

namespace FleetHelpers.NineColourRigid

/-- A balanced partition of the nine original colours. -/
def plateauGroup (g : Fin 3) : List Nat :=
  match g.val with
  | 0 => [0, 3, 8]
  | 1 => [1, 4, 7]
  | _ => [2, 5, 6]

/-- Number of accepted pairs in two blocks when the first colour is fixed. -/
def rootedBlockSize (i : Fin 9) (u v : Fin 3) : Nat :=
  ((plateauGroup u).map fun j => ((plateauGroup v).filter (edge i.val j)).length).sum

theorem rooted_block_five :
    ∀ (i : Fin 9) (u v : Fin 3), rootedBlockSize i u v = 5 := by
  decide +kernel

/-- Ordered allowed triples with one entry in each of the three specified blocks. -/
def blockTripleSize (t u v : Fin 3) : Nat :=
  ((plateauGroup t).map fun i =>
    ((plateauGroup u).map fun j =>
      ((plateauGroup v).filter (edge i j)).length).sum).sum

theorem block_triple_fifteen :
    ∀ (t u v : Fin 3), blockTripleSize t u v = 15 := by
  decide +kernel

/-- The partition into three cliques of the complement of each averaged link. -/
def plateauPart (t : Fin 3) (i : Fin 9) : Nat :=
  let partition : List Nat := match t.val with
    | 0 => [0, 0, 0, 1, 1, 1, 2, 2, 2]
    | 1 => [0, 0, 1, 1, 1, 2, 0, 2, 2]
    | _ => [0, 1, 1, 1, 2, 2, 0, 0, 2]
  partition[i.val]?.getD 0

theorem averaged_link_partition :
    ∀ (t : Fin 3) (i j : Fin 9),
      ((plateauGroup t).filter (edge i.val j.val)).length =
        (if plateauPart t i = plateauPart t j then 1 else 2) := by
  decide +kernel

end FleetHelpers.NineColourRigid
