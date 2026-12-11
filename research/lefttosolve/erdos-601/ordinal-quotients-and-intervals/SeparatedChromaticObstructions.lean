import ConnectedPieceContractions
import FiniteColorCompactness

/-! # Finite chromatic obstructions after deleting vertices -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Removing finitely many vertices from a graph of infinite chromatic number
leaves the chromatic number infinite. -/
theorem no_finite_coloring_after_deletion {V : Type} (G : SimpleGraph V)
    (bad : ∀ n : ℕ, ¬ G.Colorable n) (C : Finset V) (n : ℕ) :
    ¬ (G.induce ((C : Set V)ᶜ)).Colorable n := by
  classical
  rintro ⟨c⟩
  let A := (↑C : Type) ⊕ Fin n
  let col (x : V) : A := if h : x ∈ C then Sum.inl ⟨x,h⟩ else Sum.inr (c ⟨x,h⟩)
  have proper {x y : V} (edge : G.Adj x y) : col x ≠ col y := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · intro eq
      have ex : col x = Sum.inl (⟨x,hx⟩ : C) := by simp [col,hx]
      have ey : col y = Sum.inl (⟨y,hy⟩ : C) := by simp [col,hy]
      have eq' := Sum.inl.inj (ex.symm.trans (eq.trans ey))
      exact edge.ne (congrArg Subtype.val eq')
    · simp [col,hx,hy]
    · simp [col,hx,hy]
    · intro eq
      have ex : col x = Sum.inr (c ⟨x,hx⟩) := by simp [col,hx]
      have ey : col y = Sum.inr (c ⟨y,hy⟩) := by simp [col,hy]
      exact c.valid (show (G.induce ((C : Set V)ᶜ)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from edge)
        (Sum.inr.inj (ex.symm.trans (eq.trans ey)))
  exact bad (Fintype.card A) ⟨G.recolorOfEquiv (Fintype.equivFin A) (Coloring.mk col proper)⟩

/-- Every finite deletion leaves a finite connected induced subgraph
which misses any given finite palette. -/
theorem connected_chromatic_obstruction_avoiding {V : Type} (G : SimpleGraph V)
    (bad : ∀ n : ℕ, ¬ G.Colorable n) (C : Finset V) (n : ℕ) :
    ∃ F : Finset V, (∀ x ∈ F, x ∉ C) ∧ (G.induce (F : Set V)).Connected ∧
      ¬ (G.induce (F : Set V)).Colorable n := by
  classical
  let D := (C : Set V)ᶜ
  obtain ⟨L,fail⟩ := finite_chromatic_obstruction (G.induce D) n
    (no_finite_coloring_after_deletion G bad C n)
  let H := (G.induce D).induce (L : Set D)
  obtain ⟨K,miss⟩ := Classical.not_forall.mp (H.colorable_iff_forall_connectedComponent.not.mp fail)
  let e (x : K) : V := x.val.val.val
  let F := Finset.univ.image e
  have incl (x : K) : e x ∈ F := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  let f : K.toSimpleGraph →g G.induce (F : Set V) := ⟨fun x => ⟨e x,incl x⟩,fun h => h⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y,_,h⟩ := Finset.mem_image.mp x.property
    exact ⟨y,Subtype.ext h⟩
  refine ⟨F,?_,?_,fun h => miss (Colorable.of_hom f h)⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.val.val.property
  · have kc := K.connected_toSimpleGraph
    obtain ⟨x⟩ := kc.nonempty
    refine { preconnected := ?_, nonempty := ⟨f x⟩ }
    intro a b
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact (kc.preconnected x y).map f

/-- Infinite chromatic number in a rayless graph is equivalent to the
existence of pairwise anticomplete finite connected induced subgraphs
whose chromatic numbers exceed 0, 1, 2, ... in that order. -/
theorem rayless_infinite_chromatic_iff_separated_obstructions {V : Type} (G : SimpleGraph V)
    (ray : ¬ HasRay G) :
    (∀ n : ℕ, ¬ G.Colorable n) ↔ ∃ F : ℕ → Finset V,
      (∀ n, (G.induce (F n : Set V)).Connected ∧ ¬ (G.induce (F n : Set V)).Colorable n) ∧
      ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  constructor
  · intro bad
    choose pick avoid conn hard using connected_chromatic_obstruction_avoiding G bad
    let pool : ℕ → Finset V := Nat.rec ∅ (fun n C => C ∪ pick C n)
    let E (i : ℕ) := pick (pool i) i
    have mono : Monotone pool := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
    have sep {i j : ℕ} (lt : i < j) {x : V} (hx : x ∈ E i) : x ∉ E j := by
      have member : x ∈ pool (i+1) := Finset.mem_union_right _ hx
      exact fun hy => avoid (pool j) j x hy (mono (Nat.succ_le_of_lt lt) member)
    have disj (i j : ℕ) (ne : i ≠ j) : Disjoint (E i : Set V) (E j : Set V) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases lt_or_gt_of_ne ne with h | h
      · exact sep h hx hy
      · exact sep h hy hx
    obtain ⟨S,size,anti⟩ := full_separated_connected_pieces G ray (fun i => (E i : Set V))
      disj (fun i => (conn (pool i) i).preconnected)
    let : Infinite S := Cardinal.aleph0_le_mk_iff.mp (by rw [size]; simp)
    let f := Nat.Subtype.orderIsoOfNat S
    have inc : StrictMono (fun i => (f i).val) := fun _ _ h => f.strictMono h
    refine ⟨fun i => E (f i).val,fun i => ⟨conn _ _,fun h => hard _ _ (h.mono (inc.id_le i))⟩,?_⟩
    intro i j ij x hx y hy
    have ne : (f i).val ≠ (f j).val := fun h => ij (inc.injective h)
    exact ⟨fun h => Set.disjoint_left.mp (disj _ _ ne) hx (h ▸ hy),
      anti _ (f i).property _ (f j).property ne _ hx _ hy⟩
  · rintro ⟨F,fail,_⟩ n h
    exact (fail n).2 (Colorable.of_hom (Embedding.induce (F n : Set V)).toHom h)

end OrdinalRay

#print axioms OrdinalRay.no_finite_coloring_after_deletion
#print axioms OrdinalRay.connected_chromatic_obstruction_avoiding
#print axioms OrdinalRay.rayless_infinite_chromatic_iff_separated_obstructions
