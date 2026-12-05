import W390PackingBridge

namespace W390Packing

variable {U V : Type*} [Fintype U] [DecidableEq V]

/-- For every covered host vertex, choose its own slot. Distinct vertices use distinct slots. -/
theorem exists_slot_lift (f : U → V) (S : Finset V) (h : S ⊆ Finset.univ.image f) :
    ∃ e : S → U, Function.Injective e ∧ ∀ a : S, f (e a) = a.val := by
  classical
  have hall (s : S) : ∃ x, f x = s.val := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (h s.property)
    exact ⟨x, hx⟩
  choose e he using hall
  exact ⟨e, fun s t hst => Subtype.ext ((he s).symm.trans ((congrArg f hst).trans (he t))), he⟩

/-- In particular, a covered four-set can be read in order at four distinct slots. -/
theorem ordered_four_lift (f : U → V) (S : Finset V) (hs : S.card = 4)
    (h : S ⊆ Finset.univ.image f) :
    ∃ e : Fin 4 ↪ U, Finset.univ.image (fun i => f (e i)) = S := by
  classical
  obtain ⟨w, hinj, hw⟩ := exists_slot_lift f S h
  let z : S ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hs)
  let e : Fin 4 ↪ U := z.symm.toEmbedding.trans ⟨w, hinj⟩
  refine ⟨e, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change f (w (z.symm i)) ∈ S
    rw [hw]
    exact (z.symm i).property
  · intro hx
    let a : S := ⟨x, hx⟩
    refine Finset.mem_image.mpr ⟨z a, Finset.mem_univ _, ?_⟩
    change f (w (z.symm (z a))) = x
    rw [z.symm_apply_apply, hw]

variable [Fintype V] [DecidableEq U]

noncomputable def coveringMaps (U : Type*) [Fintype U] (S : Finset V) : Finset (U → V) := by
  classical
  exact Finset.univ.filter (fun f => S ⊆ Finset.univ.image f)

/-- Covering one particular four-set chooses four slots and leaves all other slots free. -/
theorem card_coveringMaps_le (S : Finset V) (hS : S.card = 4) :
    (coveringMaps U S).card ≤ (Fintype.card U) ^ 4 * (Fintype.card V) ^ (Fintype.card U - 4) := by
  classical
  let E := (Finset.univ : Finset (S → U)).filter Function.Injective
  let fixed := fun e : S → U =>
    (Finset.univ : Finset (U → V)).filter (fun f => ∀ a : S, f (e a) = a.val)
  have hE : E.card ≤ (Fintype.card U) ^ 4 := by
    simpa only [Fintype.card_fun, Fintype.card_coe, hS] using Finset.card_le_univ E
  have hfixed (e : S → U) (he : e ∈ E) :
      (fixed e).card ≤ (Fintype.card V) ^ (Fintype.card U - 4) := by
    let D := (Finset.univ.image e)ᶜ
    have hD : Fintype.card D = Fintype.card U - 4 := by
      rw [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injective _ (Finset.mem_filter.mp he).2,
        Finset.card_univ, Fintype.card_coe, hS]
    have hle : (fixed e).card ≤ (Finset.univ : Finset (D → V)).card := by
      apply Finset.card_le_card_of_injOn (fun f (x : D) => f x.val)
      · exact fun _ _ => Finset.mem_univ _
      · intro f hf g hg heq
        funext x
        by_cases hx : x ∈ Finset.univ.image e
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          exact ((Finset.mem_filter.mp hf).2 a).trans ((Finset.mem_filter.mp hg).2 a).symm
        · exact congrFun heq ⟨x, Finset.mem_compl.mpr hx⟩
    simpa only [Finset.card_univ, Fintype.card_fun, hD] using hle
  have hsub : coveringMaps U S ⊆ E.biUnion fixed := by
    intro f hf
    obtain ⟨e, he, hall⟩ := exists_slot_lift f S (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
  calc
    (coveringMaps U S).card ≤ (E.biUnion fixed).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E, (fixed e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, (Fintype.card V) ^ (Fintype.card U - 4) := Finset.sum_le_sum hfixed
    _ = E.card * (Fintype.card V) ^ (Fintype.card U - 4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hE

/-- A union bound for all assignments of the slots, allowing arbitrary repetitions. -/
theorem four_set_union_bound (B : Finset (Finset V)) (hB : ∀ S ∈ B, S.card = 4) :
    (B.biUnion (coveringMaps U)).card ≤
      B.card * (Fintype.card U) ^ 4 * (Fintype.card V) ^ (Fintype.card U - 4) := by
  classical
  calc
    _ ≤ ∑ S ∈ B, (coveringMaps U S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ B, (Fintype.card U) ^ 4 * (Fintype.card V) ^ (Fintype.card U - 4) :=
      Finset.sum_le_sum fun S hS => card_coveringMaps_le S (hB S hS)
    _ = _ := by simp [Nat.mul_assoc]

end W390Packing
