import FullFiniteRowIndependence

/-! # Contracting disjoint connected parts in rayless graphs -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Join two different parts exactly when an edge of the original graph
has one endpoint in each. The parts need not exhaust the vertex set. -/
def pieceInteraction {I V : Type} (G : SimpleGraph V) (B : I → Set V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : B i, ∃ y : B j, G.Adj x.val y.val
  symm := ⟨fun _ _ ⟨ne,x,y,edge⟩ => ⟨ne.symm,y,x,edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Contracting pairwise disjoint connected vertex sets preserves raylessness,
even when the individual sets have arbitrary infinite cardinalities. -/
theorem rayless_piece_interaction {I V : Type} (G : SimpleGraph V) (ray : ¬ HasRay G)
    (B : I → Set V) (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (conn : ∀ i (x y : B i), (G.induce (B i)).Reachable x y) :
    ¬ HasRay (pieceInteraction G B) := by
  classical
  rintro ⟨p,inj,edges⟩
  have cross (n : ℕ) : ∃ x : B (p n), ∃ y : B (p (n+1)), G.Adj x.val y.val := (edges n).2
  choose leave arrive edge using cross
  let enter : (n : ℕ) → B (p n)
    | 0 => leave 0
    | n+1 => arrive n
  let P (n : ℕ) := (conn (p n) (enter n) (leave n)).some.toPath
  let w (n : ℕ) : (G.induce (B (p n))).Walk (enter n) (leave n) := (P n).val
  apply ray
  apply hasRay_of_path_segments G (fun n => (w n).length) (fun n k => ((w n).getVert k).val)
  · intro i j a b ha hb eq
    have ij : i = j := by
      by_contra ne
      have d := Set.disjoint_left.mp (disj (p i) (p j) (fun h => ne (inj h)))
      exact d ((w i).getVert a).property (eq ▸ ((w j).getVert b).property)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb (Subtype.ext eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using edge n

/-- Every infinite family of disjoint connected vertex sets in a rayless
graph has an equally large subfamily with no edges between different sets.
Neither the sizes of the sets nor the cofinality of the index cardinal is restricted. -/
theorem full_separated_connected_pieces {I V : Type} [Infinite I] (G : SimpleGraph V)
    (ray : ¬ HasRay G) (B : I → Set V) (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (conn : ∀ i (x y : B i), (G.induce (B i)).Reachable x y) :
    ∃ S : Set I, #S = #I ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y := by
  let Q := pieceInteraction G B
  let idx (z : Σ _ : I, Fin 1) := z.1
  have inj : Function.Injective idx := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change i = j at eq
    subst j
    exact congrArg (Sigma.mk i) (Subsingleton.elim x y)
  let K := Q.comap idx
  have rayK : ¬ HasRay K := by
    rintro ⟨f,distinct,step⟩
    exact rayless_piece_interaction G ray B disj conn ⟨idx ∘ f,inj.comp distinct,step⟩
  have many : ∃ k : ℕ, {i : I | (fun _ : I => (0 : ℕ)) i = k}.Infinite :=
    ⟨0,by simpa using (Set.infinite_univ : (Set.univ : Set I).Infinite)⟩
  obtain ⟨S,size,ind⟩ := (finite_rows_force_full_independence_iff (fun _ : I => 0)).mpr (Or.inr many) K rayK
  refine ⟨S,size,?_⟩
  intro i hi j hj ne x hx y hy edge
  exact ind hi hj ne ⟨ne,0,0,ne,⟨x,hx⟩,⟨y,hy⟩,edge⟩

end OrdinalRay

#print axioms OrdinalRay.rayless_piece_interaction
#print axioms OrdinalRay.full_separated_connected_pieces
