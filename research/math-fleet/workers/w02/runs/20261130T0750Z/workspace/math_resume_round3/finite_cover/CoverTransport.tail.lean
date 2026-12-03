namespace MathFleetColorCover

universe u_transport v_transport w_transport

/-- Transport an actual cover along a graph isomorphism, with no minimum convention involved. -/
theorem covers_iso
    {V : Type u_transport} {W : Type v_transport} {J : Type w_transport}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : J → Set V) {k : ℕ} (hc : Covers G I k) :
    Covers H (fun j => {x : W | e.symm x ∈ I j}) k := by
  intro c a
  let c' : G.Coloring (Fin k) := c.comp e.toHom
  obtain ⟨j, hj⟩ := hc c' a
  refine ⟨j, ?_⟩
  intro b hb
  obtain ⟨x, hx, hcx⟩ := hj b hb
  refine ⟨e x, ?_, ?_⟩
  · simpa only [Set.mem_setOf_eq, RelIso.symm_apply_apply] using hx
  · exact hcx

/-- Graph isomorphisms transport the independence requirement of a cover. -/
theorem independent_cover_iso
    {V : Type u_transport} {W : Type v_transport} {J : Type w_transport}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : J → Set V) (hI : ∀ j, G.IsIndepSet (I j)) :
    ∀ j, H.IsIndepSet {x : W | e.symm x ∈ I j} := by
  intro j x hx y hy _ hxy
  have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.toHom.map_adj hxy
  exact hI j hx hy (G.ne_of_adj hxy') hxy'

/-- An independent cover indexed by an arbitrary finite type bounds tau by its cardinality. -/
theorem tau_le_card_index
    {V : Type u_transport} {J : Type v_transport} [Fintype J]
    (G : SimpleGraph V) (I : J → Set V) {k : ℕ}
    (hI : ∀ j, G.IsIndepSet (I j)) (hc : Covers G I k) :
    tau G k ≤ Fintype.card J := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact tau_le_of_cover G (fun j => I (e j)) (fun j => hI (e j))
    (covers_reindex G I hc e e.surjective)

/-- The canonical reverse decomposition supplies an independent family when the whole graph
is triangle-free. -/
theorem independent_neighborhoodsAt
    {V : Type u_transport} (G : SimpleGraph V) (a : V)
    (htriangle : G.CliqueFree 3) :
    ∀ j, (baseAt G a).IsIndepSet (neighborhoodsAt G a j) := by
  have hN := G.isIndepSet_neighborSet_of_triangleFree htriangle a
  have hext : (extension (baseAt G a) (neighborhoodsAt G a)).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (decompositionIso G a hN).isContained htriangle
  exact ((cliqueFree_three_iff (baseAt G a) (neighborhoodsAt G a)).mp hext).2

/-- Every non-k-colorable triangle-free graph bounds the cover cost of each canonical base. -/
theorem tau_base_le_card
    {V : Type u_transport} (G : SimpleGraph V) (a : V)
    [Fintype (CloneAt G a)] {k : ℕ}
    (htriangle : G.CliqueFree 3) (hnot : ¬ G.Colorable k) :
    tau (baseAt G a) k ≤ Fintype.card (CloneAt G a) := by
  have hN := G.isIndepSet_neighborSet_of_triangleFree htriangle a
  exact tau_le_card_index (baseAt G a) (neighborhoodsAt G a)
    (independent_neighborhoodsAt G a htriangle)
    ((not_colorable_at_iff G a hN k).mp hnot)

/-- An attained independent cover constructs the next chromatic number and its exact order. -/
theorem attained_cover_extension
    {V : Type u_transport} [Fintype V] (G : SimpleGraph V)
    (htriangle : G.CliqueFree 3) {k : ℕ} (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (tau G k) → Set V,
      (extension G I).CliqueFree 3 ∧
      (extension G I).chromaticNumber = (k : ℕ∞) + 1 ∧
      Fintype.card (V ⊕ Option (Fin (tau G k))) = Fintype.card V + tau G k + 1 := by
  obtain ⟨I, hI, hc⟩ := tau_attained G htriangle hchromatic
  refine ⟨I, cliqueFree_three G I htriangle hI, ?_, ?_⟩
  · exact (chromaticNumber_eq_succ_iff G I hk
      (SimpleGraph.chromaticNumber_le_iff_colorable.mp hchromatic.le)).mpr hc
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Nat.add_assoc]

/-- Reindex the constructed extension and insert it into the literal finite order minimum. -/
theorem minimum_order_le_card_add_tau
    {V : Type u_transport} [Fintype V] (G : SimpleGraph V)
    (htriangle : G.CliqueFree 3) {k : ℕ} (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = (k : ℕ∞) + 1} ≤ Fintype.card V + tau G k + 1 := by
  classical
  obtain ⟨I, hItriangle, hIchromatic, hIcard⟩ :=
    attained_cover_extension G htriangle hk hchromatic
  let E := extension G I
  let n := Fintype.card V + tau G k + 1
  let H : SimpleGraph (Fin n) := E.overFin (n := n) hIcard
  let e : E ≃g H := E.overFinIso (n := n) hIcard
  apply Nat.sInf_le
  refine ⟨H, SimpleGraph.CliqueFree.comap e.symm.isContained hItriangle, ?_⟩
  exact (SimpleGraph.chromaticNumber_congr e).symm.trans hIchromatic

end MathFleetColorCover
