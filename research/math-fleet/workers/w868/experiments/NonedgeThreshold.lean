import W868Draft.ShiftCertificates

set_option autoImplicit false
set_option warningAsError true

namespace W868.NonedgeThreshold
open Set Filter
open W868.CoordinateUltrafilters
universe u
variable {V : Type u}

def pointEmbedding : V ↪ Set (Set V) :=
  ⟨point, by
    intro x y h
    have a : ({x} : Set V) ∈ point x := by simp [point]
    have b : ({x} : Set V) ∈ point y := h ▸ a
    exact (show y = x from b).symm⟩

def AllPrincipal (V : Type u) : Prop :=
  ∀ U : Ultrafilter V, CountableInterFilter (U : Filter V) → ∃ x, U = pure x

theorem image_is_limit (h : AllPrincipal V) (G : SimpleGraph V) :
    (G.map (pointEmbedding (V := V))).Adj = EdgeLimit G := by
  funext p q
  apply propext
  rw [SimpleGraph.map_adj,closed_edge_image G h]
  constructor
  · rintro ⟨x,y,xy,rfl,rfl⟩
    exact ⟨x,y,rfl,rfl,xy⟩
  · rintro ⟨x,y,rfl,rfl,xy⟩
    exact ⟨x,y,xy,rfl,rfl⟩

theorem all_graphs_embedding (h : AllPrincipal V) (G : SimpleGraph V) :
    ∃ (I : Type u) (H : SimpleGraph (Set I)) (f : V ↪ Set I),
      NonedgeCertificates H.Adj ∧ (∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (∀ p q, H.Adj p q → ∃ x y, p = f x ∧ q = f y) := by
  refine ⟨Set V,G.map pointEmbedding,pointEmbedding,?_,fun _ _ => SimpleGraph.map_adj_apply,?_⟩
  · rw [image_is_limit h G]
    exact limit_has_certificates G
  · intro p q pq
    obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj pointEmbedding G p q).1 pq
    exact ⟨x,y,rfl,rfl⟩

/-- Even the weakest universal demand on triangle-free graphs on this carrier
is equivalent to the existence of induced representations for every graph. -/
theorem sharp_threshold [Infinite V] [LinearOrder V] :
    AllPrincipal V ↔ ∀ G : SimpleGraph V, G.CliqueFree 3 →
      ∃ (I : Type u) (H : SimpleGraph (Set I)) (f : V → Set I),
        NonedgeCertificates H.Adj ∧ ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  classical
  constructor
  · intro all G _
    obtain ⟨I,H,f,cert,iso,_⟩ := all_graphs_embedding all G
    exact ⟨I,H,f,cert,fun x y xy => (iso x y).2 xy⟩
  · intro represent U c
    let _ := c
    by_contra np
    have free (a : V) : ({a} : Set V) ∉ U := by
      intro ha
      obtain ⟨x,_,hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton a) ha
      exact np ⟨x,hx⟩
    have card : Cardinal.mk (V × V) = Cardinal.mk V := by
      simpa only [Cardinal.mk_prod,Cardinal.lift_id] using
        (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk V))
    let e := Classical.choice (Cardinal.eq.mp card)
    let G := (W868.ShiftCertificates.graph (V := V)).map (e : (V × V) ≃ V).toEmbedding
    have tf : G.CliqueFree 3 :=
      SimpleGraph.cliqueFree_map_iff.2 W868.ShiftCertificates.triangle_free
    obtain ⟨I,H,f,cert,hom⟩ := represent G tf
    apply W868.ShiftCertificates.no_cube_hom U free H cert
    exact ⟨fun x => f (e x),fun x y xy => hom _ _ (SimpleGraph.map_adj_apply.2 xy)⟩

end W868.NonedgeThreshold
#print axioms W868.NonedgeThreshold.image_is_limit
#print axioms W868.NonedgeThreshold.all_graphs_embedding
#print axioms W868.NonedgeThreshold.sharp_threshold
