import RamseyModuleReplacement

namespace Erdos77Modules

open Erdos77Bounds

noncomputable def selectedOrder {V : Type*} [Fintype V] (p : V→Prop) : ℕ:=by
  classical
  exact (Finset.univ.filter p).card

private def outsideEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) :
    G ↪g attach G H touch where
  __ := Function.Embedding.inl
  map_rel_iff' := Iff.rfl

/-- The external vertices joined red to the module avoid both a red clique
that extends a maximum red clique of the module, and the ambient blue clique. -/
theorem touching_order_lt {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l) :
    selectedOrder touch<SimpleGraph.classicalRamsey (k-H.cliqueNum) l :=by
  classical
  let X:=Finset.univ.filter touch
  obtain ⟨M,largest⟩:=H.exists_isNClique_cliqueNum
  by_contra! enough
  have cut : SimpleGraph.classicalRamsey (k-H.cliqueNum) l≤X.card:=enough
  rcases clique_or_compl_of_classicalRamsey_le_card G (k-H.cliqueNum) l X cut with
    ⟨P,sub,hit⟩|⟨P,_,hit⟩
  · have cl : (attach G H touch).IsClique (P.disjSum M):=by
      rintro (a|a) ha (b|b) hb ne
      · exact hit.isClique (Finset.inl_mem_disjSum.mp ha) (Finset.inl_mem_disjSum.mp hb)
          (fun eq=>ne (congrArg Sum.inl eq))
      · exact (Finset.mem_filter.mp (sub (Finset.inl_mem_disjSum.mp ha))).2
      · exact (Finset.mem_filter.mp (sub (Finset.inl_mem_disjSum.mp hb))).2
      · exact largest.isClique (Finset.inr_mem_disjSum.mp ha) (Finset.inr_mem_disjSum.mp hb)
          (fun eq=>ne (congrArg Sum.inr eq))
    have card : (P.disjSum M).card=k-H.cliqueNum+H.cliqueNum:=by
      rw [Finset.card_disjSum,hit.card_eq,largest.card_eq]
    exact (red.mono (show k≤k-H.cliqueNum+H.cliqueNum by omega)) (P.disjSum M) ⟨cl,card⟩
  · have incl:=(SimpleGraph.Embedding.complEquiv (outsideEmbedding G H touch)).isContained
    exact (SimpleGraph.CliqueFree.comap incl blue) P hit

/-- The two uniform external classes together fit in the two residual Ramsey
orders less one each. No maximality is required for this count. -/
theorem outside_order_bound {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l) :
    Fintype.card V+2≤SimpleGraph.classicalRamsey (k-H.cliqueNum) l+
      SimpleGraph.classicalRamsey (l-Hᶜ.cliqueNum) k :=by
  classical
  have left:=touching_order_lt G H touch red blue
  have opposite : (attach Gᶜ Hᶜ (fun v=>¬touch v)).CliqueFree l:=by
    rwa [←compl_attach]
  have original : (attach Gᶜ Hᶜ (fun v=>¬touch v))ᶜ.CliqueFree k:=by
    rwa [←compl_attach,compl_compl]
  have right:=touching_order_lt Gᶜ Hᶜ (fun v=>¬touch v) opposite original
  have total : selectedOrder touch+selectedOrder (fun v=>¬touch v)=Fintype.card V:=by
    unfold selectedOrder
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  omega

/-- A single homogeneous module in a genuine critical graph couples the original
order to three exact Ramsey numbers at its two internal and residual scales. -/
theorem module_scale_bound {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l) :
    SimpleGraph.classicalRamsey k l+2≤
      SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)+
      SimpleGraph.classicalRamsey (k-H.cliqueNum) l+
      SimpleGraph.classicalRamsey (l-Hᶜ.cliqueNum) k :=by
  have inside:=module_is_critical G H touch critical red blue
  have external:=outside_order_bound G H touch red blue
  omega

end Erdos77Modules

#print axioms Erdos77Modules.touching_order_lt
#print axioms Erdos77Modules.outside_order_bound
#print axioms Erdos77Modules.module_scale_bound
