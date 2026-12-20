import RaylessComponentInduction

namespace OrdinalRay

open Set SimpleGraph

/-- On a rayless graph, choose a color from each prescribed infinite list
while avoiding a symmetric conflict relation. Each chosen color may forbid
finitely many choices at each adjacent vertex, with no uniform bound. -/
theorem rayless_finite_conflict_selection {V C : Type} [Nonempty C] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (ban : V → V → C → Set C) (finite : ∀ v w c, (ban v w c).Finite)
    (symm : ∀ v w, G.Adj v w → ∀ a b, b ∈ ban v w a ↔ a ∈ ban w v b)
    (lists : V → Set C) (infinite : ∀ v, (lists v).Infinite) :
    ∃ f : V → C, (∀ v, f v ∈ lists v) ∧ ∀ v w, G.Adj v w → f w ∉ ban v w (f v) := by
  classical
  let P (S : Set V) := ∀ L : V → Set C, (∀ v ∈ S, (L v).Infinite) →
    ∃ f : V → C, (∀ v ∈ S, f v ∈ L v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ∉ ban v w (f v)
  have components : ClosedUnderComponents G P := by
    intro S all L many
    let H := G.induce S
    have each (k : H.ConnectedComponent) := all k L
      (fun v hv => many v ((inducedComponentSet_properties G S k).1 hv))
    choose colors allowed proper using each
    let tag (v : S) := H.connectedComponentMk v
    let f (v : V) := if h : v ∈ S then colors (tag ⟨v,h⟩) v else Classical.choice inferInstance
    refine ⟨f,?_,?_⟩
    · intro v hv
      have part : v ∈ inducedComponentSet G S (tag ⟨v,hv⟩) := ⟨⟨v,hv⟩,rfl,rfl⟩
      simpa [f,hv] using allowed _ v part
    · intro v hv w hw edge
      let a : S := ⟨v,hv⟩
      let b : S := ⟨w,hw⟩
      have e : H.Adj a b := edge
      have eq : tag a = tag b := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e
      have va : v ∈ inducedComponentSet G S (tag a) := ⟨a,rfl,rfl⟩
      have wb : w ∈ inducedComponentSet G S (tag a) := ⟨b,eq.symm,rfl⟩
      simpa [f,hv,hw,← eq,a,b] using proper (tag a) v va w wb edge
  have restore (S : Set V) (r : V) (old : P (S \ {r})) : P S := by
    intro L many
    by_cases hr : r ∈ S
    · obtain ⟨a,ha⟩ := (many r hr).nonempty
      let M (v : V) := L v \ ban r v a
      obtain ⟨g,allowed,proper⟩ := old M
        (by
          intro v hv short
          apply many v hv.1
          apply (short.union (finite r v a)).subset
          intro z hz
          by_cases forbidden : z ∈ ban r v a
          · exact Or.inr forbidden
          · exact Or.inl ⟨hz,forbidden⟩)
      let f (v : V) := if v = r then a else g v
      refine ⟨f,?_,?_⟩
      · intro v hv
        by_cases h : v = r
        · subst v
          simpa [f] using ha
        · simpa [f,h] using (allowed v ⟨hv,h⟩).1
      · intro v hv w hw edge
        by_cases e : v = r
        · subst v
          have ne : w ≠ r := edge.ne.symm
          simpa [f,ne] using (allowed w ⟨hw,ne⟩).2
        · by_cases d : w = r
          · subst w
            simpa [f,e] using (fun bad => (allowed v ⟨hv,e⟩).2 ((symm v r edge _ _).mp bad))
          · simpa [f,e,d] using proper v ⟨hv,e⟩ w ⟨hw,d⟩ edge
    · have eq : S \ {r} = S := by
        ext v
        exact ⟨fun h => h.1,fun h => ⟨h, fun e => hr ((Set.mem_singleton_iff.mp e) ▸ h)⟩⟩
      rw [eq] at old
      exact old L many
  obtain ⟨f,allowed,proper⟩ := rayless_component_induction G rayless P components restore Set.univ
    lists (fun v _ => infinite v)
  exact ⟨f,fun v => allowed v trivial,fun v w e => proper v trivial w trivial e⟩

/-- In particular every rayless graph is countably list-colorable, for
arbitrary infinite lists drawn from a common palette. -/
theorem listColoring_of_rayless {V C : Type} [Nonempty C] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (L : V → Set C) (infinite : ∀ v, (L v).Infinite) :
    ∃ c : G.Coloring C, ∀ v, c v ∈ L v := by
  obtain ⟨f,allowed,proper⟩ := rayless_finite_conflict_selection G rayless
    (fun _ _ a => {a}) (fun _ _ a => Set.finite_singleton a) (fun _ _ _ a b => eq_comm) L infinite
  exact ⟨SimpleGraph.Coloring.mk f (fun {v w} e eq => proper v w e eq.symm),allowed⟩

end OrdinalRay

#print axioms OrdinalRay.rayless_finite_conflict_selection
#print axioms OrdinalRay.listColoring_of_rayless
