namespace W405
open SimpleGraph
open scoped Classical

private def withMark {U : Type} (F : SimpleGraph U) (x y : U) : SimpleGraph U :=
  F ⊔ SimpleGraph.edge x y

private theorem markedAdjacent {U : Type} (F : SimpleGraph U) {x y u v : U} (xy : x ≠ y) :
    (withMark F x y).Adj u v ↔ F.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  change F.Adj u v ∨ (SimpleGraph.edge x y).Adj u v ↔ _
  rw [edge_adj]
  grind

private theorem deleteMark {U : Type} (F : SimpleGraph U) {x y : U} (missing : ¬ F.Adj x y) :
    (withMark F x y).deleteEdges {s(x,y)} = F := by
  have unchanged : F.deleteEdges {s(x,y)} = F := by
    apply deleteEdges_eq_self.mpr
    simpa using missing
  simp [withMark, unchanged]

private theorem degreeMarked {U : Type} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj]
    (x y : U) (xy : x ≠ y) (missing : ¬ F.Adj x y)
    (dx : F.degree x = 2) (dy : F.degree y = 2)
    (interior : ∀ v, v ≠ x → v ≠ y → F.degree v = 3) :
    ∀ v, (withMark F x y).degree v = 3 := by
  classical
  intro v
  by_cases vx : v = x
  · subst v
    have h : (withMark F x y).neighborFinset x = insert y (F.neighborFinset x) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert, markedAdjacent F xy]
      grind
    have ny : y ∉ F.neighborFinset x := fun h => missing ((F.mem_neighborFinset x y).mp h)
    rw [← card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem ny,
      card_neighborFinset_eq_degree, dx]
  by_cases vy : v = y
  · subst v
    have h : (withMark F x y).neighborFinset y = insert x (F.neighborFinset y) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert, markedAdjacent F xy]
      grind
    have nx : x ∉ F.neighborFinset y := fun h => missing ((F.mem_neighborFinset y x).mp h).symm
    rw [← card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem nx,
      card_neighborFinset_eq_degree, dy]
  have h : (withMark F x y).neighborFinset v = F.neighborFinset v := by
    ext u
    simp only [mem_neighborFinset, markedAdjacent F xy]
    grind
  rw [← card_neighborFinset_eq_degree, h, card_neighborFinset_eq_degree, interior v vx vy]

/-- A proper cut through the terminals gains the marked edge. A cut with the terminals on
one side already has a crossing edge after any one edge is deleted. -/
private theorem markCross {U : Type} (F : SimpleGraph U) (x y : U) (xy : x ≠ y)
    (missing : ¬ F.Adj x y)
    (cuts : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∀ a b : U, ∃ u ∈ S, ∃ v ∉ S,
      F.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b)))
    (a b : U) (S : Set U) (hi : S.Nonempty) (ho : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v ∉ S, ((withMark F x y).deleteEdges {s(a,b)}).Adj u v := by
  classical
  obtain ⟨u,hu,v,hv,uv,diff⟩ := cuts S hi ho a b
  by_cases eq : s(u,v) = s(a,b)
  · have side : ¬ (x ∈ S ↔ y ∈ S) := fun h => diff h eq
    have fresh : s(x,y) ≠ s(a,b) := by
      intro h
      apply missing
      change s(x,y) ∈ F.edgeSet
      rw [h, ← eq]
      exact uv
    have e : (withMark F x y).Adj x y := (markedAdjacent F xy).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have d : ((withMark F x y).deleteEdges {s(a,b)}).Adj x y :=
      deleteEdges_adj.mpr ⟨e,fresh⟩
    by_cases xs : x ∈ S
    · exact ⟨x,xs,y,fun ys => side ⟨fun _ => ys,fun _ => xs⟩,d⟩
    · have ys : y ∈ S := by by_contra h; exact side ⟨fun h' => (xs h').elim,fun h' => (h h').elim⟩
      exact ⟨y,ys,x,xs,d.symm⟩
  · exact ⟨u,hu,v,hv,deleteEdges_adj.mpr ⟨(markedAdjacent F xy).2 (Or.inl uv),eq⟩⟩

private theorem reachedAcross {U : Type} (H : SimpleGraph U) (s : U)
    (cross : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ v ∉ S, H.Adj u v) :
    H.Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨s,fun t => ?_⟩
  by_contra ht
  obtain ⟨u,(hu : H.Reachable s u),v,hv,uv⟩ := cross {w | H.Reachable s w}
    ⟨s,Reachable.rfl⟩ ⟨t,ht⟩
  exact hv (hu.trans uv.reachable)

end W405

namespace W405
open SimpleGraph
open scoped Classical

private theorem pullLift {V U T : Type} (G : SimpleGraph V) (r : V)
    (J : SimpleGraph T) (F : SimpleGraph U) (f : J ≃g F) (x y : T)
    (h : Lift G r F (f x) (f y)) : Lift G r J x y := by
  rcases h with one | two
  · left
    intro p hp
    simpa only [Walk.length_map] using one (p.map f.toHom) (hp.map f.injective)
  · right
    intro p hp j hj
    simpa only [Walk.length_map] using two (p.map f.toHom) (hp.map f.injective) j hj

theorem complete {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V) (r : V)
    (F : SimpleGraph U) [DecidableRel F.Adj] (x y : U)
    (small : Fintype.card U < Fintype.card V) (ne : x ≠ y) (missing : ¬ F.Adj x y)
    (dx : F.degree x = 2) (dy : F.degree y = 2)
    (interior : ∀ v, v ≠ x → v ≠ y → F.degree v = 3)
    (cuts : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∀ a b : U, ∃ u ∈ S, ∃ v ∉ S,
      F.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b)))
    (noCycle : ¬ Dyadic F) (lift : Lift G r F x y) : Marked G r := by
  classical
  let e := Fintype.equivFin U
  let J := F.comap e.symm
  let f : J ≃g F := Iso.comap e.symm F
  let a := e x
  let b := e y
  have ax : f a = x := e.symm_apply_apply x
  have by' : f b = y := e.symm_apply_apply y
  have ab : a ≠ b := fun h => ne (e.injective h)
  have absent : ¬ J.Adj a b := by
    intro h
    apply missing
    simpa only [ax,by'] using f.map_rel_iff.mpr h
  have da : J.degree a = 2 := by rw [← f.degree_eq a, ax]; exact dx
  have db : J.degree b = 2 := by rw [← f.degree_eq b, by']; exact dy
  have di (v : Fin (Fintype.card U)) (va : v ≠ a) (vb : v ≠ b) : J.degree v = 3 := by
    rw [← f.degree_eq v]
    apply interior
    · exact fun h => va (f.injective (h.trans ax.symm))
    · exact fun h => vb (f.injective (h.trans by'.symm))
  have jc (S : Set (Fin (Fintype.card U))) (hi : S.Nonempty) (ho : Sᶜ.Nonempty)
      (c d : Fin (Fintype.card U)) : ∃ u ∈ S, ∃ v ∉ S, J.Adj u v ∧
      ((a ∈ S ↔ b ∈ S) → s(u,v) ≠ s(c,d)) := by
    let T := e ⁻¹' S
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := ho
    have hS : T.Nonempty := ⟨e.symm s, by simpa [T] using hs⟩
    have hT : Tᶜ.Nonempty := ⟨e.symm t, by simpa [T] using ht⟩
    obtain ⟨u,hu,v,hv,uv,diff⟩ := cuts T hS hT (e.symm c) (e.symm d)
    refine ⟨e u,hu,e v,hv,?_,?_⟩
    · change F.Adj (e.symm (e u)) (e.symm (e v))
      simpa using uv
    · intro h eq
      apply diff h
      simpa only [Sym2.map_mk, Equiv.symm_apply_apply] using congrArg (Sym2.map e.symm) eq
  let H := withMark J a b
  have dconn (u v : Fin (Fintype.card U)) : (H.deleteEdges {s(u,v)}).Connected :=
    reachedAcross _ a (markCross J a b ab absent jc u v)
  have hc : H.Connected := (dconn a b).mono (deleteEdges_le _)
  have hb ⦃u v : Fin (Fintype.card U)⦄ (_ : H.Adj u v) : ¬ H.IsBridge s(u,v) := by
    intro br
    exact isBridge_iff.mp br ((dconn u v).preconnected u v)
  have edge : H.Adj a b := (markedAdjacent J ab).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  refine ⟨Fintype.card U,small,H,fun _ _ => Classical.propDecidable _,a,b,edge,hc,
    degreeMarked J a b ab absent da db di,@hb,?_⟩
  change ¬ Dyadic ((withMark J a b).deleteEdges {s(a,b)}) ∧
    Lift G r ((withMark J a b).deleteEdges {s(a,b)}) a b
  rw [deleteMark J absent]
  constructor
  · rintro ⟨k,v,c,hk,cy,len⟩
    exact noCycle ⟨k,f v,c.map f.toHom,hk,cy.map f.injective,(c.length_map f.toHom).trans len⟩
  · apply pullLift G r J F f a b
    simpa only [ax,by'] using lift

end W405
