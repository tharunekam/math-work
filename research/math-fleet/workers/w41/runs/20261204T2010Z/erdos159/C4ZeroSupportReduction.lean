import C4IndependentCounting

/-!
# Exact independence number after deleting a closed neighborhood

Let `I` be a maximum independent set and `J ⊆ I`. The residual vertices
outside `J` with no neighbors in `J` induce a graph with independence number
exactly `|(I \ J)|`. An independent residual family can be joined to `J`,
so maximum cardinality bounds it by `|(I \ J)|`; the old surviving roots
attain that bound.

This is an ordinary finite-graph statement. It needs no C4-freeness,
private-neighbor hypothesis, or quantitative assumption on the residual.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- An independent family disjoint and anticomplete to `J ⊆ I` fits within `I \ J`. -/
theorem independent_anticomplete_card_le_sdiff [Finite V] [DecidableEq V]
    {I J K : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I)
    (hK : G.IsIndepSet K) (hJK : Disjoint J K)
    (hanti : ∀ v ∈ J, ∀ w ∈ K, ¬ G.Adj v w) :
    K.card ≤ (I \ J).card := by
  have hUnion : G.IsIndepSet (J ∪ K : Finset V) := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haJ | haK
    · rcases Finset.mem_union.mp hb with hbJ | hbK
      · exact hI.isIndepSet (hJI haJ) (hJI hbJ) hab
      · exact hanti a haJ b hbK
    · rcases Finset.mem_union.mp hb with hbJ | hbK
      · exact fun hadj => hanti b hbJ a haK hadj.symm
      · exact hK haK hbK hab
  have hbound := hI.maximum (J ∪ K) hUnion
  rw [Finset.card_union_of_disjoint hJK] at hbound
  have hsplit : (I \ J).card + J.card = I.card :=
    Finset.card_sdiff_add_card_eq_card hJI
  omega

/-- Delete the closed neighborhood of the specified root set `J`. -/
noncomputable def zeroSupportResidual [Fintype V] (J : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w)

@[simp] theorem mem_zeroSupportResidual [Fintype V] {J : Finset V} {v : V} :
    v ∈ zeroSupportResidual G J ↔ v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w := by
  classical
  simp only [zeroSupportResidual, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every surviving old independent root belongs to the residual. -/
theorem sdiff_subset_zeroSupportResidual [Fintype V] [DecidableEq V]
    {I J : Finset V} (hI : G.IsIndepSet I) (hJI : J ⊆ I) :
    I \ J ⊆ zeroSupportResidual G J := by
  intro v hv
  apply (mem_zeroSupportResidual G).mpr
  refine ⟨(Finset.mem_sdiff.mp hv).2, ?_⟩
  intro w hw hvw
  exact hI (Finset.mem_sdiff.mp hv).1 (hJI hw) hvw.ne hvw

/-- Every independent ambient family contained in the residual satisfies the exact bound. -/
theorem zeroSupportResidual_independent_card_le [Fintype V] [DecidableEq V]
    {I J K : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I)
    (hK : G.IsIndepSet K) (hKU : K ⊆ zeroSupportResidual G J) :
    K.card ≤ (I \ J).card := by
  apply independent_anticomplete_card_le_sdiff G hI hJI hK
  · apply Finset.disjoint_left.mpr
    intro v hvJ hvK
    exact ((mem_zeroSupportResidual G).mp (hKU hvK)).1 hvJ
  · intro v hvJ w hwK hvw
    exact ((mem_zeroSupportResidual G).mp (hKU hwK)).2 v hvJ hvw.symm

/--
The residual's actual induced graph has a maximum independent set of size
`|(I \ J)|`. The witness is the surviving old roots, viewed in the residual
vertex subtype.
-/
theorem zeroSupportResidual_exists_maximum [Fintype V] [DecidableEq V]
    {I J : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) :
    ∃ S : Finset (↑(zeroSupportResidual G J) : Set V),
      (G.induce (↑(zeroSupportResidual G J) : Set V)).IsMaximumIndepSet S ∧
        S.card = (I \ J).card := by
  classical
  let U := zeroSupportResidual G J
  let H := G.induce (↑U : Set V)
  let T : Finset V := I \ J
  have hTU : T ⊆ U := sdiff_subset_zeroSupportResidual G hI.isIndepSet hJI
  let S : Finset U := Finset.univ.filter (fun v : U => (v : V) ∈ T)
  have hScard : S.card = T.card := by
    apply Finset.card_bij (fun (v : U) _ => (v : V))
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro a _ha b _hb hab
      exact Subtype.ext hab
    · intro v hv
      refine ⟨⟨v, hTU hv⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hS : H.IsIndepSet S := by
    intro a ha b hb hab hadj
    have haT : (a : V) ∈ T := (Finset.mem_filter.mp ha).2
    have hbT : (b : V) ∈ T := (Finset.mem_filter.mp hb).2
    have habV : (a : V) ≠ (b : V) := fun heq => hab (Subtype.ext heq)
    exact hI.isIndepSet (Finset.mem_sdiff.mp haT).1
      (Finset.mem_sdiff.mp hbT).1 habV hadj
  have hSmax : H.IsMaximumIndepSet S := by
    refine ⟨hS, ?_⟩
    intro K hK
    let K₀ : Finset V := K.image (fun v : U => (v : V))
    have hK₀ : G.IsIndepSet K₀ := by
      intro a ha b hb hab hadj
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have hab' : a' ≠ b' :=
        fun heq => hab (congrArg (fun v : U => (v : V)) heq)
      exact hK ha' hb' hab' hadj
    have hK₀U : K₀ ⊆ U := by
      intro v hv
      obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hv
      exact a.property
    have hK₀card : K₀.card = K.card := Finset.card_image_of_injective K
      (Subtype.val_injective : Function.Injective (fun v : U => (v : V)))
    calc
      K.card = K₀.card := hK₀card.symm
      _ ≤ (I \ J).card := zeroSupportResidual_independent_card_le G hI hJI hK₀ hK₀U
      _ = S.card := hScard.symm
  exact ⟨S, hSmax, hScard⟩

/-- The actual Mathlib independence number of the residual induced graph. -/
theorem zeroSupportResidual_indepNum [Fintype V] [DecidableEq V]
    {I J : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) :
    (G.induce (↑(zeroSupportResidual G J) : Set V)).indepNum = (I \ J).card := by
  obtain ⟨S, hS, hcard⟩ := zeroSupportResidual_exists_maximum G hI hJI
  exact (SimpleGraph.maximumIndepSet_card_eq_indepNum
    (G := G.induce (↑(zeroSupportResidual G J) : Set V)) S hS).symm.trans hcard

/-- For old outside vertices, residual membership is exactly support inside `I \ J`. -/
theorem outside_mem_zeroSupportResidual_iff [Fintype V] [DecidableEq V]
    {I J : Finset V} {q : V} (hJI : J ⊆ I) (hq : q ∉ I) :
    q ∈ zeroSupportResidual G J ↔
      ∀ v ∈ I, G.Adj q v → v ∈ I \ J := by
  constructor
  · intro hres v hv hqv
    apply Finset.mem_sdiff.mpr
    refine ⟨hv, ?_⟩
    intro hvJ
    exact ((mem_zeroSupportResidual G).mp hres).2 v hvJ hqv
  · intro hsupport
    apply (mem_zeroSupportResidual G).mpr
    constructor
    · exact fun hqJ => hq (hJI hqJ)
    · intro v hvJ hqv
      exact (Finset.mem_sdiff.mp (hsupport v (hJI hvJ) hqv)).2 hvJ

end Erdos159Research
