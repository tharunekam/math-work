module
public import CanonicalMasks
public section
namespace Erdos132.Coverage.CanonicalOrderPlacement
open CanonicalRestriction CanonicalMasks

/-- An injective reindexing of the six model sites and a colour relabelling give the
ordered placement checked at the 720 leaves of the finite enumeration. -/
def of_reindex (code : Nat) (g : Matrix) (p : Fin 6 → Fin 6) (q : Colour → Colour)
    (site_inj : ∀ a b, p a = p b → a = b) (colour_inj : ∀ a b, q a = q b → a = b)
    (edge : ∀ i j, i ≠ j → g i j = q (model code (p i) (p j))) :
    Placement code (view g id).1 (view g id).2 := by
  let order := (List.finRange 6).map p
  have read (i : Fin 6) : (order[i.val]?.getD 0) = p i := by
    have h : order = List.ofFn p := List.map_ofFn (f := fun i : Fin 6 => i) (g := p)
    simp only [h, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  refine ⟨order, by simp [order], ?_, q, colour_inj, ?_, ?_⟩
  · exact List.Pairwise.map p (fun a b ne h => ne (site_inj a b h)) (List.nodup_finRange 6)
  · simp only [view, id_eq, read, List.map_cons, List.map_nil, edge 0 1 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  · simp only [view, id_eq, read, List.map_cons, List.map_nil, edge 0 5 (by decide), edge 1 5 (by decide), edge 2 5 (by decide), edge 3 5 (by decide), edge 4 5 (by decide)]

end Erdos132.Coverage.CanonicalOrderPlacement
#print axioms Erdos132.Coverage.CanonicalOrderPlacement.of_reindex
