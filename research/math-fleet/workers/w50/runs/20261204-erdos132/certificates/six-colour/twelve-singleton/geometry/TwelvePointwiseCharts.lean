import TwelvePhysicalCount

namespace Erdos132.TwelveSingleton
open Finset
open OMA.S_erdos_132 (rareDistances)

/-- A chart reads a labelled edge directly from its two physical endpoints. -/
def Reads (f : Fin 12 ↪ Site) (value : Nat → ℝ) (edges : List IndexEdge)
    (labels : List Nat) : Prop :=
  ∀ (k : Nat) (edge : k<edges.length) (label : k<labels.length),
    measured f edges[k] = value labels[k]

theorem face_lengths (c : Card) (i : Fin 7) :
    (coreHues (face c i.val)).length=45 ∧ (profile c i.val).length=10 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem Reads.map_eq {f : Fin 12 ↪ Site} {value : Nat → ℝ}
    {edges : List IndexEdge} {labels : List Nat}
    (h : Reads f value edges labels) (sizes : edges.length=labels.length) :
    edges.map (measured f) = labels.map value := by
  apply List.ext_getElem (by simpa only [List.length_map] using sizes)
  intro k left right
  simpa only [List.getElem_map] using
    h k (by simpa only [List.length_map] using left) (by simpa only [List.length_map] using right)

/-- Entry-by-entry endpoint form of the join. No multiplicity, rarity or
distinctness premise is required of the two input spoke profiles. -/
theorem canonical_join_at_edges {tree : Tree} {inputs : List Card}
    (forward : inputs.all (cardCheck tree)=true) (back : tree.checked inputs=true)
    {c d : Card} (hc : c∈inputs) (hd : d∈inputs) {i j : Fin 7}
    (same : face c i.val=face d j.val) {f : Fin 12 ↪ Site} {value : Nat → ℝ}
    (separate : Set.InjOn value (↑(range 6) : Set Nat))
    (common : Reads f value commonEdges (coreHues (face c i.val)))
    (left : Reads f value spokes10 (profile c i.val))
    (right : Reads f value spokes11 (profile d j.val))
    (singleton : dist (f 10) (f 11)=value 5) : (rareDistances (physicalSites f)).card=4 := by
  have sizesC := face_lengths c i
  have sizesD := face_lengths d j
  have common_eq := common.map_eq (show commonEdges.length=(coreHues (face c i.val)).length
    from sizesC.1.symm)
  have left_eq := left.map_eq (show spokes10.length=(profile c i.val).length from sizesC.2.symm)
  have right_eq := right.map_eq (show spokes11.length=(profile d j.val).length from sizesD.2.symm)
  exact canonical_join_of_checks forward back hc hd i.isLt j.isLt same separate
    (List.Perm.of_eq common_eq) left_eq right_eq singleton

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.face_lengths
#print axioms Erdos132.TwelveSingleton.Reads.map_eq
#print axioms Erdos132.TwelveSingleton.canonical_join_at_edges
