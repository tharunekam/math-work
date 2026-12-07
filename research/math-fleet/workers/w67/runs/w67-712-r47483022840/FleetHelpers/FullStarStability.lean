import FleetHelpers.FullStarColourNecessity

namespace FleetHelpers.FullStarStability
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity

variable {V : Type*} [Fintype V] [DecidableEq V]

def unused (G : Finset (Finset (Enlarged V))) :=
  pairs (V:=V) \ (rootLink G false∪rootLink G true)

theorem unusedBound (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G)
    (d : ℕ) (loss : (base G).card+(Fintype.card V).choose 2+Fintype.card V≤G.card+d) :
    (unused G).card≤d := by
  classical
  have usage := usedSlotCount G u
  have sep := fullSeparate G safe full
  have hs : rootLink G false∪rootLink G true⊆pairs :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have both := card_union_of_disjoint sep
  have total : (pairs (V:=V)).card=(Fintype.card V).choose 2 := by simp [pairs]
  have unusedSize : (unused G).card=(pairs (V:=V)).card-(rootLink G false∪rootLink G true).card :=
    card_sdiff_of_subset hs
  have sizeBound := card_le_card hs
  omega

/-- The inherited colouring works on the entire old vertex set after removing
only the old triples that contain a missing pair. -/
theorem survivingTriples (G : Finset (Finset (Enlarged V))) (safe : ¬G.ContainsCompleteHypergraph 3 4)
    (F : Finset (Finset V)) (sub : F⊆base G)
    (intact : ∀ T∈F,∀ P∈T.powersetCard 2,P∉unused G) :
    bichromatic F (red G) := by
  classical
  intro T ht b
  by_contra! constant
  apply rootAvoids G safe T (sub ht) b
  intro P hp
  have pair : P∈pairs := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩
  have used : P∈rootLink G false∪rootLink G true := by
    by_contra missing
    exact intact T ht P hp (mem_sdiff.mpr ⟨pair,missing⟩)
  have same := constant P hp
  cases b with
  | true => exact of_decide_eq_true same
  | false =>
    rcases mem_union.mp used with f|t
    · exact (mem_filter.mp f).2
    · have painted : red G P=true := decide_eq_true (mem_filter.mp t).2
      rw [painted] at same
      contradiction


/-- Any vertex cover of the unused pairs suffices. -/
theorem afterVertexCover (G : Finset (Finset (Enlarged V)))
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (C : Finset V)
    (cover : ∀ P∈unused G,∃ v∈P,v∈C) :
    bichromatic ((base G).filter (fun T => Disjoint T C)) (red G) := by
  classical
  apply survivingTriples G safe _ (filter_subset _ _)
  intro T ht P hp hu
  obtain ⟨v,hv,covered⟩ := cover P hu
  exact disjoint_left.mp (mem_filter.mp ht).2 ((mem_powersetCard.mp hp).1 hv) covered

/-- A cover of size at most the number of missing pairs always exists. -/
theorem existsSmallCover (G : Finset (Finset (Enlarged V))) :
    ∃ C : Finset V, C.card≤(unused G).card ∧ ∀ P∈unused G,∃ v∈P,v∈C := by
  classical
  have nonempty (P : ↥(unused G)) : P.val.Nonempty := by
    have pair := (mem_sdiff.mp P.property).1
    have size : P.val.card=2 := (mem_powersetCard.mp pair).2
    exact Finset.card_pos.mp (by omega)
  let pick (P : ↥(unused G)) := (nonempty P).choose
  refine ⟨(unused G).attach.image pick,?_,?_⟩
  · have bound : ((unused G).attach.image pick).card≤(unused G).attach.card := card_image_le
    simpa using bound
  · intro P hp
    let p : ↥(unused G) := ⟨P,hp⟩
    exact ⟨pick p,(nonempty p).choose_spec,mem_image.mpr ⟨p,mem_attach _ _,rfl⟩⟩

def shadow (F : Finset (Finset V)) := F.biUnion (fun T => T.powersetCard 2)

/-- Every pair-disjoint collection of old obstructions charges distinct
missing pairs, so its size bounds the full-star deficiency from below. -/
theorem obstructionPacking {I : Type*} [Fintype I] (G : Finset (Finset (Enlarged V)))
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (core : I→Finset (Finset V))
    (sub : ∀ i,core i⊆base G) (obstruction : ∀ i,¬bichromatic (core i) (red G))
    (separate : ∀ i j : I,i≠j → Disjoint (shadow (core i)) (shadow (core j))) :
    Fintype.card I≤(unused G).card := by
  classical
  have witness (i : I) : ∃ P : Finset V,P∈unused G ∧ P∈shadow (core i) := by
    by_contra! noPair
    apply obstruction i
    apply survivingTriples G safe (core i) (sub i)
    intro T ht P hp hu
    exact noPair P hu (mem_biUnion.mpr ⟨T,ht,hp⟩)
  let selected (i : I) : ↥(unused G) := ⟨(witness i).choose,(witness i).choose_spec.1⟩
  have mark (i : I) : (selected i).val∈shadow (core i) := (witness i).choose_spec.2
  have different : Function.Injective selected := by
    intro i j eq
    by_contra ij
    have same : (selected i).val=(selected j).val := congrArg Subtype.val eq
    exact disjoint_left.mp (separate i j ij) (mark i) (same.symm ▸ mark j)
  simpa using Fintype.card_le_of_injective selected different

theorem stability (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G)
    (d : ℕ) (loss : (base G).card+(Fintype.card V).choose 2+Fintype.card V≤G.card+d) :
    ∃ C : Finset V,C.card≤d ∧ bichromatic ((base G).filter (fun T => Disjoint T C)) (red G) := by
  obtain ⟨C,size,cover⟩ := existsSmallCover G
  exact ⟨C,size.trans (unusedBound G u safe full d loss),afterVertexCover G safe C cover⟩

theorem packingDeficit {I : Type*} [Fintype I] (G : Finset (Finset (Enlarged V)))
    (u : G.IsUniform 3) (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G)
    (d : ℕ) (loss : (base G).card+(Fintype.card V).choose 2+Fintype.card V≤G.card+d)
    (core : I→Finset (Finset V)) (sub : ∀ i,core i⊆base G)
    (obstruction : ∀ i,¬bichromatic (core i) (red G))
    (separate : ∀ i j : I,i≠j → Disjoint (shadow (core i)) (shadow (core j))) : Fintype.card I≤d :=
  (obstructionPacking G safe core sub obstruction separate).trans (unusedBound G u safe full d loss)

#print axioms stability
#print axioms packingDeficit

#print axioms unusedBound
#print axioms survivingTriples
#print axioms afterVertexCover
#print axioms existsSmallCover
#print axioms obstructionPacking
end FleetHelpers.FullStarStability
