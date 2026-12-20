import RaylessInductionCriterion

namespace OrdinalRay

open Set SimpleGraph

/-- Every nonempty connected induced vertex set has a vertex adjacent
to every other vertex in that set. -/
def DominatedRegionsOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ A : Set V, A ⊆ S → A.Nonempty → ConnectedCutsOn G A →
    ∃ r ∈ A, ∀ x ∈ A, x ≠ r → G.Adj r x

/-- A rayless supergraph on S with a dominating vertex in each
nonempty connected region. Outside S its edges have no significance. -/
def DominatingCompletionOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ H : SimpleGraph V, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) ∧
    (¬ HasRayIn H S) ∧ DominatedRegionsOn H S

/-- If no internal edge leaves B, a connected subset meeting B lies entirely in B. -/
theorem connected_region_subset_of_closed {V : Type} (G : SimpleGraph V) {A B : Set V}
    (cuts : ConnectedCutsOn G A) (meet : (A ∩ B).Nonempty)
    (closed : ∀ x ∈ A ∩ B, ∀ y ∈ A, G.Adj x y → y ∈ B) : A ⊆ B := by
  intro y hy
  by_contra out
  have outside : (A \ (A ∩ B)).Nonempty := ⟨y,hy,fun h => out h.2⟩
  obtain ⟨u,hu,v,hv,edge⟩ := cuts (A ∩ B) Set.inter_subset_left meet outside
  exact hv.2 ⟨hv.1,closed u hu v hv.1 edge⟩

/-- Adjoining a universal vertex preserves the completion property. -/
theorem dominatingCompletion_restore {V : Type} (G : SimpleGraph V) (S : Set V) (r : V)
    (old : DominatingCompletionOn G (S \ {r})) : DominatingCompletionOn G S := by
  classical
  obtain ⟨K,containsEdge,no,dominates⟩ := old
  let H : SimpleGraph V := {
    Adj := fun x y => K.Adj x y ∨ (x = r ∧ y ≠ r) ∨ (y = r ∧ x ≠ r)
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm)
      (fun p => p.elim (fun k => Or.inr (Or.inr k)) (fun k => Or.inr (Or.inl k)))⟩
    loopless := ⟨fun x h => h.elim (fun e => K.loopless.irrefl x e)
      (fun p => p.elim (fun k => k.2 k.1) (fun k => k.2 k.1))⟩ }
  have restrict {x y : V} (hx : x ≠ r) (hy : y ≠ r) (e : H.Adj x y) : K.Adj x y :=
    e.elim id (fun p => p.elim (fun k => (hx k.1).elim) (fun k => (hy k.1).elim))
  refine ⟨H,?_,?_,?_⟩
  · intro x hx y hy e
    by_cases a : x = r
    · exact Or.inr (Or.inl ⟨a,fun b => e.ne (a.trans b.symm)⟩)
    · by_cases b : y = r
      · exact Or.inr (Or.inr ⟨b,a⟩)
      · exact Or.inl (containsEdge x ⟨hx,a⟩ y ⟨hy,b⟩ e)
  · apply raylessOn_restore_vertex H S r
    rintro ⟨f,inj,inside,edges⟩
    exact no ⟨f,inj,inside,fun n => restrict (inside n).2 (inside (n+1)).2 (edges n)⟩
  · intro A sub ne cuts
    by_cases root : r ∈ A
    · exact ⟨r,root,fun _ _ diff => Or.inr (Or.inl ⟨rfl,diff⟩)⟩
    · have diff {x : V} (hx : x ∈ A) : x ≠ r := fun eq => root (eq ▸ hx)
      have cutsK : ConnectedCutsOn K A := by
        intro B incl both rest
        obtain ⟨u,hu,v,hv,e⟩ := cuts B incl both rest
        exact ⟨u,hu,v,hv,restrict (diff (incl hu)) (diff hv.1) e⟩
      obtain ⟨x,hx,dom⟩ := dominates A (fun _ h => ⟨sub h,diff h⟩) ne cutsK
      exact ⟨x,hx,fun y hy e => Or.inl (dom y hy e)⟩

end OrdinalRay

#print axioms OrdinalRay.connected_region_subset_of_closed
#print axioms OrdinalRay.dominatingCompletion_restore
