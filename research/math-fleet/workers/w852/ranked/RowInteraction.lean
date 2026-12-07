import IndependentSpectrum

namespace OrdinalRay

open Set Ordinal SimpleGraph Erdos601

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Equal-sized independent subsets in noninteracting rows combine in
their lexicographic order. The graph and the chosen row subsets can vary. -/
theorem product_mem_spectrum_of_independent_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) {J : Set I}
    (separate : (rowInteraction G).IsIndepSet J) (β : Ordinal.{0})
    (rows : ∀ i : J, β ∈ independentSpectrum (G.comap (fun x : V => toLex (i.val,x)))) :
    β * typeLT J ∈ independentSpectrum G := by
  classical
  choose A free size using rows
  let e (i : J) : β.ToType ≃o A i := (OMA.Erdos601EHM.exists_orderIso_toType (size i)).some.symm
  let f : (J ×ₗ β.ToType) → I ×ₗ V := fun z =>
    toLex ((ofLex z).1.val, (e (ofLex z).1 (ofLex z).2).val)
  have inc : StrictMono f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at h
    cases h with
    | left _ _ ij => exact Prod.Lex.left _ _ ij
    | right _ xy => exact Prod.Lex.right _ ((e _).strictMono xy)
  refine ⟨f '' (Set.univ : Set (J ×ₗ β.ToType)), (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ ⟨⟨i,x⟩, _, rfl⟩ _ ⟨⟨j,y⟩, _, rfl⟩ ne edge
    by_cases eq : i = j
    · subst j
      apply (isIndepSet_iff _).mp (free i) (e i x).property (e i y).property _ edge
      intro same
      exact ne (congrArg (fun v : V => toLex (i.val,v)) same)
    · have ij : i.val ≠ j.val := fun h => eq (Subtype.ext h)
      exact (isIndepSet_iff _).mp separate i.property j.property ij ⟨ij, _, _, edge⟩
  · rw [OMA.Erdos601EHM.typeLT_image_strictMono inc, OMA.Erdos601EHM.typeLT_univ,
      OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType]

/-- Pulling back a graph along a strictly increasing map cannot add
order types to its independent spectrum. -/
theorem spectrum_comap_subset {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (G : SimpleGraph Y) (f : X → Y) (inc : StrictMono f) :
    independentSpectrum (G.comap f) ⊆ independentSpectrum G := by
  rintro _ ⟨S, free, rfl⟩
  refine ⟨f '' S, ?_, OMA.Erdos601EHM.typeLT_image_strictMono inc S⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne edge
  exact free hx hy (fun eq => ne (congrArg f eq)) edge

/-- For a rayless graph, an independent set in the row-interaction graph
lifts any positive inner order type up to the size of a row. -/
theorem product_mem_spectrum_of_outer_type {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    {β γ : Ordinal.{0}} (smallβ : β ≤ typeLT V) (goodβ : HasPathOrIndepSetOfType β)
    (selected : γ ∈ independentSpectrum (rowInteraction G)) : β * γ ∈ independentSpectrum G := by
  obtain ⟨J, free, eq⟩ := selected
  rw [← eq]
  apply product_mem_spectrum_of_independent_rows G free
  intro i
  apply positive_mem_independentSpectrum _ _ smallβ goodβ
  rintro ⟨f, inj, edges⟩
  apply rayless
  refine ⟨fun n => toLex (i.val,f n), ?_, edges⟩
  exact fun _ _ same => inj (congrArg (fun z : I ×ₗ V => (ofLex z).2) same)

/-- If the graph and its row-interaction graph are both rayless, a
positive inner type and a positive outer type give an independent product. -/
theorem product_mem_spectrum_of_rayless_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (outer : ¬ HasRay (rowInteraction G)) {β γ : Ordinal.{0}}
    (smallβ : β ≤ typeLT V) (smallγ : γ ≤ typeLT I)
    (goodβ : HasPathOrIndepSetOfType β) (goodγ : HasPathOrIndepSetOfType γ) :
    β * γ ∈ independentSpectrum G := by
  exact product_mem_spectrum_of_outer_type G rayless smallβ goodβ
    (positive_mem_independentSpectrum (rowInteraction G) outer smallγ goodγ)

/-- At the first excluded endpoint of the EHM propagation interval,
every negative witness must project to a ray on its index rows. This
also rules out arbitrary disjoint row graphs as witnesses at that point. -/
theorem ray_in_interactions_at_ehm_endpoint {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (rowCount : typeLT I = (ω_ 1) ^ (ω : Ordinal.{0}))
    (rowSize : typeLT V = (ω_ 1) ^ (ω + 2 : Ordinal.{0}))
    (noFull : (ω_ 1) ^ (ω + ω : Ordinal.{0}) ∉ independentSpectrum G) :
    HasRay (rowInteraction G) := by
  classical
  by_contra noRay
  apply noFull
  have one : 1 < (ω_ 1 : Ordinal.{0}) := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have exps : (ω : Ordinal.{0}) < ω + 2 := lt_add_of_pos_right _ (by simpa only [one_add_one_eq_two] using (zero_lt_one.trans (lt_add_of_pos_right (1 : Ordinal.{0}) zero_lt_one)))
  have short := (Ordinal.opow_lt_opow_iff_right one).mpr exps
  have good : HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω : Ordinal.{0})) :=
    OMA.Erdos601EHM.erdos_hajnal_milner_1970_proof _
      (Ordinal.isSuccLimit_opow_left (Cardinal.isSuccLimit_omega 1) Ordinal.omega0_pos.ne') short
  rw [Ordinal.opow_add]
  exact product_mem_spectrum_of_rayless_rows G rayless noRay
    (short.le.trans_eq rowSize.symm) rowCount.ge good good

/-- The full type stated in the endpoint theorem is the actual carrier
type of the lexicographic presentation, since the finite exponent is absorbed. -/
theorem typeLT_ehm_endpoint_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V]
    (rowCount : typeLT I = (ω_ 1) ^ (ω : Ordinal.{0}))
    (rowSize : typeLT V = (ω_ 1) ^ (ω + 2 : Ordinal.{0})) :
    typeLT (I ×ₗ V) = (ω_ 1) ^ (ω + ω : Ordinal.{0}) := by
  rw [OMA.Erdos601EHM.typeLT_prodLex, rowSize, rowCount, ← Ordinal.opow_add, add_assoc]
  have absorb : (2 : Ordinal.{0}) + ω = ω :=
    (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp Ordinal.isPrincipal_add_omega0) _
      (by simpa only [Nat.cast_ofNat] using Ordinal.natCast_lt_omega0 2)
  rw [absorb]

/-- If a rayless graph lacks a copy of the first EHM boundary, no
uncountable independent set of its sufficiently large rows is possible. -/
theorem no_omega_one_independent_rows_at_ehm {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G) :
    ω_ 1 ∉ independentSpectrum (rowInteraction G) := by
  intro selected
  apply noFull
  have one : 1 < (ω_ 1 : Ordinal.{0}) := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have exps : (ω + 2 : Ordinal.{0}) = (ω + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
  have short : (ω_ 1 : Ordinal.{0}) ^ (ω + 1) < (ω_ 1) ^ (ω + 2) := by
    rw [exps]
    exact (Ordinal.opow_lt_opow_iff_right one).mpr (lt_add_of_pos_right _ zero_lt_one)
  have good : HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω + 1)) :=
    OMA.Erdos601EHM.erdos_hajnal_milner_1970_proof _
      (Ordinal.isSuccLimit_opow_left (Cardinal.isSuccLimit_omega 1)
        ((Ordinal.omega0_pos.trans_le le_self_add).ne')) short
  rw [exps, Ordinal.opow_add_one]
  exact product_mem_spectrum_of_outer_type G rayless largeRows good selected

/-- Every uncountable family of sufficiently large rows of a boundary
counterexample contains a ray in its own induced interaction graph. -/
theorem interactions_ray_on_uncountable_rows_at_ehm {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G)
    (J : Set I) (uncountable : Cardinal.aleph 1 ≤ Cardinal.mk J) :
    HasRay ((rowInteraction G).induce J) := by
  classical
  by_contra noRay
  apply no_omega_one_independent_rows_at_ehm G rayless largeRows noFull
  have large : (ω_ 1 : Ordinal.{0}) ≤ typeLT J := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.ord_le.mpr (by simpa only [Ordinal.card_type] using uncountable)
  have one : 1 < (ω_ 1 : Ordinal.{0}) := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have exp : (1 : Ordinal.{0}) < ω + 2 := Ordinal.one_lt_omega0.trans_le le_self_add
  have below : (ω_ 1 : Ordinal.{0}) < (ω_ 1) ^ (ω + 2) := by
    simpa using (Ordinal.opow_lt_opow_iff_right one).mpr exp
  have good := OMA.Erdos601EHM.erdos_hajnal_milner_1970_proof _ (Cardinal.isSuccLimit_omega 1) below
  apply spectrum_comap_subset (rowInteraction G) (Subtype.val : J → I) (fun _ _ h => h)
  exact positive_mem_independentSpectrum ((rowInteraction G).induce J) noRay large good

end OrdinalRay

#print axioms OrdinalRay.rowInteraction
#print axioms OrdinalRay.product_mem_spectrum_of_independent_rows
#print axioms OrdinalRay.product_mem_spectrum_of_rayless_rows
#print axioms OrdinalRay.ray_in_interactions_at_ehm_endpoint
#print axioms OrdinalRay.typeLT_ehm_endpoint_rows
#print axioms OrdinalRay.spectrum_comap_subset
#print axioms OrdinalRay.product_mem_spectrum_of_outer_type
#print axioms OrdinalRay.no_omega_one_independent_rows_at_ehm
#print axioms OrdinalRay.interactions_ray_on_uncountable_rows_at_ehm
