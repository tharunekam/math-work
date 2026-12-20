import AllUncountableRows

/-! # Independent subsets in locally countable ordinal blocks -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- If each section contains an order copy of β, their lexicographic
union contains an order copy of β times the full index order type. -/
theorem mul_type_le_of_large_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (S : Set (I ×ₗ V)) (β : Ordinal.{0})
    (large : ∀ i : I, β ≤ typeLT ({v : V | toLex (i,v) ∈ S} : Set V)) :
    β * typeLT I ≤ typeLT S := by
  classical
  let A (i : I) := ({v : V | toLex (i,v) ∈ S} : Set V)
  have emb (i : I) : Nonempty ((fun x y : β.ToType => x < y) ↪r (fun x y : A i => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using large i
  let e (i : I) := (emb i).some
  let f : (I ×ₗ β.ToType) → S := fun z =>
    ⟨toLex ((ofLex z).1,(e (ofLex z).1 (ofLex z).2).val), (e (ofLex z).1 (ofLex z).2).property⟩
  have mono : StrictMono f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at h
    cases h with
    | left _ _ ij => exact Prod.Lex.left _ _ ij
    | right _ xy => exact Prod.Lex.right _ ((e _).map_rel_iff.mpr xy)
  have h := (RelEmbedding.ofMonotone f (fun _ _ h => mono h)).ordinal_type_le
  change typeLT (I ×ₗ β.ToType) ≤ typeLT S at h
  simpa only [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType] using h

/-- A locally countable graph on an arbitrary lexicographic sum of ω₁
blocks has a full independent subset disjoint from any prescribed
countable forbidden set. This does not require the graph to be rayless. -/
theorem full_spectrum_omega_one_rows_avoiding {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (size : typeLT V = ω_ 1)
    (G : SimpleGraph (I ×ₗ V)) (degree : ∀ x, (G.neighborSet x).Countable)
    (F : Set (I ×ₗ V)) (countable : F.Countable) :
    ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧ Disjoint S F ∧ typeLT S = typeLT (I ×ₗ V) := by
  have width : #V = ℵ₁ := by
    simpa only [Ordinal.card_type, ← Cardinal.ord_aleph, Cardinal.card_ord] using congrArg Ordinal.card size
  obtain ⟨P, free, frequent⟩ := simultaneous_all_uncountable_rows width G degree
  let S := P \ F
  have inc : S ⊆ P := fun _ hx => hx.1
  refine ⟨S, (isIndepSet_iff G).mpr (fun _ hx _ hy ne => (isIndepSet_iff G).mp free (inc hx) (inc hy) ne),
    Set.disjoint_left.mpr (fun _ hs hf => hs.2 hf), le_antisymm (Ordinal.type_set_le S) ?_⟩
  rw [OMA.Erdos601EHM.typeLT_prodLex, size]
  apply mul_type_le_of_large_rows
  intro i
  let f : V → I ×ₗ V := fun v => toLex (i,v)
  have inj : Function.Injective f := fun _ _ eq => congrArg (fun z : I ×ₗ V => (ofLex z).2) eq
  let A := f ⁻¹' S
  let B := f ⁻¹' F
  have smallB : B.Countable := countable.preimage inj
  have largeA : ¬ A.Countable := by
    intro smallA
    have cover : f ⁻¹' P ⊆ A ∪ B := by
      intro x hx
      by_cases inF : f x ∈ F
      · exact Or.inr inF
      · exact Or.inl ⟨hx,inF⟩
    have ct : (f ⁻¹' P).Countable := (smallA.union smallB).mono cover
    exact Cardinal.aleph0_lt_aleph_one.not_ge ((frequent i).trans ct.le_aleph0)
  rw [← Cardinal.ord_aleph]
  apply Cardinal.ord_le.mpr
  rw [Ordinal.card_type]
  exact Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge (fun small => largeA
    (Cardinal.le_aleph0_iff_set_countable.mp small)))

end OrdinalRay

#print axioms OrdinalRay.mul_type_le_of_large_rows
#print axioms OrdinalRay.full_spectrum_omega_one_rows_avoiding
