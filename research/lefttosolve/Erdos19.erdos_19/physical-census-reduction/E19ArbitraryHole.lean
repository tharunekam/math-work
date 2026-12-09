import E19PhysicalCensus

namespace E19ArbitraryHole
open E19Certificate

def Proper (k : Nat) (L : Family) : Prop :=
  ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def relabel (e : Point ≃ Point) (L : Family) : Family := L.map e.finsetCongr.toEmbedding

private theorem placed (e : Point ≃ Point) {L : Family} {a : Block} (ha : a ∈ L) :
    e.finsetCongr a ∈ relabel e L := Finset.mem_map.mpr ⟨a,ha,rfl⟩

theorem large_relabel (e : Point ≃ Point) (L : Family) : large (relabel e L) = relabel e (large L) := by
  ext b
  constructor
  · intro hb
    obtain ⟨h,low⟩ := Finset.mem_filter.mp hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    have size : 3 ≤ a.card := by simpa using low
    exact placed e (Finset.mem_filter.mpr ⟨ha,size⟩)
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨ha,size⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨placed e ha,by simpa using size⟩

theorem support_relabel (e : Point ≃ Point) (F : Family) :
    (relabel e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨a,ha,hu⟩,eq⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a,ha,mem⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨e.finsetCongr a,placed e ha,Finset.mem_map.mpr ⟨u,mem,rfl⟩⟩

theorem pull_coloring {k : Nat} (e : Point ≃ Point) {L : Family}
    (colored : Proper k (relabel e L)) : Proper k L := by
  obtain ⟨c,proper⟩ := colored
  let send (a : L) : relabel e L := ⟨e.finsetCongr a.val,placed e a.property⟩
  refine ⟨fun a => c (send a),?_⟩
  intro a b ne meet
  apply proper (send a) (send b)
  · intro eq
    exact ne (Subtype.ext (e.finsetCongr.injective (congrArg Subtype.val eq)))
  · obtain ⟨v,hv⟩ := meet
    obtain ⟨va,vb⟩ := Finset.mem_inter.mp hv
    exact ⟨e v,Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨v,va,rfl⟩,Finset.mem_map.mpr ⟨v,vb,rfl⟩⟩⟩

/-- Choose the missing site in the original thirteen-point family, move it
to point 12, apply the census, and pull the resulting coloring back. -/
theorem color_of_named_hole (k : Nat) (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (atHole : ∀ P : Family, (∀ a ∈ large P, (12 : Point) ∉ a) →
      (∀ a ∈ large P, a.card ≤ 5) → (∀ a ∈ P, 2 ≤ a.card) →
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).card ≤ 1) →
      (∀ i j : Point, i ≠ j → ∃ b ∈ P, i ∈ b ∧ j ∈ b) → 55 ≤ P.card →
      ((large P).biUnion id).card = 12 → (¬ Proper 5 (large P)) → Proper k P) : Proper k L := by
  classical
  have fewer : ((large L).biUnion id).card < (Finset.univ : Finset Point).card := by
    rw [support,Finset.card_univ,Fintype.card_fin] <;> decide
  obtain ⟨hole,_,absent⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  let e : Point ≃ Point := Equiv.swap hole 12
  have sends : e hole = (12 : Point) := Equiv.swap_apply_left _ _
  have clear (a : Block) (ha : a ∈ large (relabel e L)) : (12 : Point) ∉ a := by
    intro member
    have covered : (12 : Point) ∈ (large (relabel e L)).biUnion id :=
      Finset.mem_biUnion.mpr ⟨a,ha,member⟩
    rw [large_relabel,support_relabel] at covered
    obtain ⟨v,hv,v12⟩ := Finset.mem_map.mp covered
    have eq : v = hole := e.injective (v12.trans sends.symm)
    exact absent (eq ▸ hv)
  have upper' (b : Block) (hb : b ∈ large (relabel e L)) : b.card ≤ 5 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hb).1
    simpa using upper a ha
  have minimum' (b : Block) (hb : b ∈ relabel e L) : 2 ≤ b.card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    simpa using minimum a ha
  have linear' (a : Block) (ha : a ∈ relabel e L) (b : Block) (hb : b ∈ relabel e L)
      (diff : a ≠ b) : (a ∩ b).card ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    have ne : x ≠ y := fun eq => diff (congrArg e.finsetCongr eq)
    change (x.map e.toEmbedding ∩ y.map e.toEmbedding).card ≤ 1
    rw [← Finset.map_inter,Finset.card_map]
    exact linear x hx y hy ne
  have pairs' (i j : Point) (ne : i ≠ j) : ∃ b ∈ relabel e L, i ∈ b ∧ j ∈ b := by
    have distinct : e.symm i ≠ e.symm j := fun h => ne (e.symm.injective h)
    obtain ⟨a,ha,hi,hj⟩ := pairs _ _ distinct
    exact ⟨e.finsetCongr a,placed e ha,Finset.mem_map.mpr ⟨e.symm i,hi,e.apply_symm_apply i⟩,
      Finset.mem_map.mpr ⟨e.symm j,hj,e.apply_symm_apply j⟩⟩
  have many' : 55 ≤ (relabel e L).card := by simpa [relabel] using many
  have support' : ((large (relabel e L)).biUnion id).card = 12 := by
    rw [large_relabel,support_relabel,Finset.card_map,support]
  have critical' : ¬ Proper 5 (large (relabel e L)) := by
    rw [large_relabel]
    exact fun h => critical (pull_coloring e h)
  exact pull_coloring e (atHole (relabel e L) clear upper' minimum' linear' pairs' many' support' critical')

theorem color_of_classified_geometry (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (classify : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows) : Proper 13 L := by
  apply color_of_named_hole 13 L minimum linear pairs upper many support critical
  intro P clear upperP minimumP linearP pairsP manyP supportP criticalP
  exact E19PhysicalCensus.color_of_classified_geometry P clear upperP minimumP linearP
    pairsP manyP supportP criticalP classify

theorem color_from_census (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (catalog : Nat → List (List Nat))
    (geometries : ∀ rows, E19CensusOrder.Geometry rows →
      ∃ model ∈ catalog rows.length, E19Unordered.Equivalent 12 rows model)
    (palettes : ∀ k ≤ 11, E19PaletteJoin.CoveredList (catalog k)) : Proper 13 L := by
  apply color_of_classified_geometry L minimum linear pairs upper many support critical
  intro rows geo
  obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
  have short : rows.length ≤ 11 := by
    rw [p.length_eq]
    exact E19CensusBound.length_le_eleven legal
  exact E19PaletteTransport.classify_from_catalog (palettes rows.length short) (geometries rows geo)

end E19ArbitraryHole
#print axioms E19ArbitraryHole.large_relabel
#print axioms E19ArbitraryHole.support_relabel
#print axioms E19ArbitraryHole.pull_coloring
#print axioms E19ArbitraryHole.color_from_census
#print axioms E19ArbitraryHole.color_of_classified_geometry
#print axioms E19ArbitraryHole.color_of_named_hole
