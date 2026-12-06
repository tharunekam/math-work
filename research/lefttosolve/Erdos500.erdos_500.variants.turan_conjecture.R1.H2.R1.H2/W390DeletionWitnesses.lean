import W390CleanFacts
import W390SevenPattern

namespace W390DeletionWitnesses

open W390SevenPattern

abbrev Vertex := Fin 7
abbrev Graph := Finset (Finset Vertex)

private def t (a b c : Vertex) : Finset Vertex := {a, b, c}

/-- The seven labelled hosts from the vertex-deletion certificate.
Host vertex zero is the pivot. Vertices one through six correspond in order
to the six remaining pattern vertices, with the deleted vertex skipped. -/
def witness (d : Fin 7) : Graph :=
  match d.val with
  | 0 =>
      {t 0 1 2, t 0 1 3, t 0 1 5, t 0 2 3, t 0 2 6, t 0 3 6,
       t 1 2 4, t 1 2 5, t 1 3 4, t 1 4 5, t 1 5 6, t 2 3 4,
       t 2 3 5, t 2 4 6, t 2 5 6, t 3 4 6, t 3 5 6}
  | 1 =>
      {t 0 1 2, t 0 1 3, t 0 1 4, t 0 2 3, t 0 2 6, t 0 3 6,
       t 1 2 4, t 1 2 5, t 1 3 5, t 1 4 5, t 1 4 6, t 2 3 4,
       t 2 3 5, t 2 4 6, t 2 5 6, t 3 4 6, t 3 5 6}
  | 2 | 3 =>
      {t 0 1 2, t 0 1 3, t 0 1 4, t 0 2 3, t 0 2 5, t 0 3 6,
       t 1 2 4, t 1 2 6, t 1 3 5, t 1 3 6, t 1 4 5, t 1 4 6,
       t 2 3 4, t 2 3 5, t 2 4 5, t 2 5 6, t 3 4 6, t 3 5 6}
  | 4 =>
      {t 0 1 2, t 0 1 3, t 0 1 4, t 0 2 3, t 0 2 4, t 0 2 5,
       t 0 3 4, t 0 3 6, t 0 4 6, t 1 2 6, t 1 3 5, t 1 3 6,
       t 1 4 5, t 1 4 6, t 2 3 5, t 2 4 5, t 2 5 6, t 3 4 5,
       t 3 5 6, t 4 5 6}
  | 5 =>
      {t 0 1 2, t 0 1 3, t 0 1 4, t 0 1 5, t 0 2 3, t 0 2 4,
       t 0 3 4, t 0 3 6, t 0 4 6, t 1 2 6, t 1 3 5, t 1 4 5,
       t 1 5 6, t 2 3 5, t 2 3 6, t 2 4 5, t 2 4 6, t 3 4 5,
       t 3 5 6, t 4 5 6}
  | _ =>
      {t 0 1 2, t 0 1 3, t 0 1 4, t 0 1 5, t 0 2 3, t 0 2 4,
       t 0 2 6, t 0 3 4, t 1 2 5, t 1 3 5, t 1 3 6, t 1 4 6,
       t 1 5 6, t 2 3 5, t 2 3 6, t 2 4 5, t 2 4 6, t 2 5 6,
       t 3 4 5, t 3 4 6}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem uniform : ∀ d : Fin 7, witness d ⊆ (Finset.univ : Finset Vertex).powersetCard 3 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem quartet_table (d : Fin 7) :
    ∀ S ∈ (Finset.univ : Finset Vertex).powersetCard 4,
      let k := ((witness d).filter (fun e => e ⊆ S)).card
      k ≠ 1 ∧ k ≠ 4 := by
  fin_cases d <;> decide +kernel

theorem clean_four (d : Fin 7) (S : Finset Vertex) (hS : S.card = 4) :
    ((witness d).hypergraphInduce S).card ≠ 1 ∧
      ((witness d).hypergraphInduce S).card ≠ 4 :=
  quartet_table d S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)

theorem clean (d : Fin 7) : W390Structure.Clean (witness d) :=
  (W390Clone.cleanOn_univ_iff (witness d) (uniform d)).mp
    (fun S _ hS => clean_four d S hS)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem pivot_link : ∀ (d : Fin 7) (i j : Fin 6),
    ({0, i.succ, j.succ} : Finset Vertex) ∈ witness d ↔
      ({d.succAbove i, d.succAbove j} : Finset (Fin 7)) ∈ patternEdges := by
  decide +kernel

/-- Deleting any vertex leaves the entire punctured link at zero of a
clean, three-uniform host. The equivalence covers every ordered pair. -/
theorem every_deletion (d : Fin 7) :
    ∃ G : Graph, G ⊆ (Finset.univ : Finset Vertex).powersetCard 3 ∧
      W390Structure.Clean G ∧ ∀ i j : Fin 6,
        ({0, i.succ, j.succ} : Finset Vertex) ∈ G ↔
          ({d.succAbove i, d.succAbove j} : Finset (Fin 7)) ∈ patternEdges :=
  ⟨witness d, uniform d, clean d, pivot_link d⟩

end W390DeletionWitnesses
