import W863ProductDeformation
import W863DeformedSupport

/-! Transfer the product deformation into an ambient subset by any parametrizing
homeomorphism. The resulting bounding chain lies in that ambient subset. -/

namespace W863ProductTransport

open OMA.S_wp_hodge_conjecture W863ProductDeformation

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {X : Set E}

def ambientImage (h : B ≃ₜ X) (S : Set B) : Set E := (fun b : B => (h b).val) '' S

theorem image_subset (h : B ≃ₜ X) (S : Set B) : ambientImage h S ⊆ X := by
  rintro x ⟨b, _, rfl⟩
  exact (h b).property

theorem mem_ambientImage_iff (h : B ≃ₜ X) (S : Set B) (x : X) :
    x.val ∈ ambientImage h S ↔ h.symm x ∈ S := by
  constructor
  · rintro ⟨b, hb, eq⟩
    have he : h b = x := Subtype.ext eq
    rw [← he, h.symm_apply_apply]
    exact hb
  · intro hS
    exact ⟨h.symm x, hS, congrArg Subtype.val (h.apply_symm_apply x)⟩

noncomputable def toParameter (h : B ≃ₜ X) (S : Set B) : C(ambientImage h S, S) :=
  let inc := ContinuousMap.inclusion (image_subset h S)
  ⟨fun u => ⟨h.symm (inc u), (mem_ambientImage_iff h S (inc u)).mp u.property⟩,
    (h.symm.continuous.comp inc.continuous).subtype_mk _⟩

def fromParameter (h : B ≃ₜ X) (S : Set B) : C(S, ambientImage h S) :=
  ⟨fun b => ⟨(h b.val).val, ⟨b.val, b.property, rfl⟩⟩,
    (continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)).subtype_mk _⟩

/-- Transport the map and the whole homotopy, with endpoints expressed as inclusions
of the actual ambient images. -/
theorem transport (h : B ≃ₜ X) (S T : Set B) (r : C(S, T))
    (H : ContinuousMap.Homotopic (forget S) ((forget T).comp r)) :
    ∃ R : C(ambientImage h S, ambientImage h T),
      ContinuousMap.Homotopic (ContinuousMap.inclusion (image_subset h S))
        ((ContinuousMap.inclusion (image_subset h T)).comp R) := by
  obtain ⟨H⟩ := H
  let R := (fromParameter h T).comp (r.comp (toParameter h S))
  refine ⟨R, ⟨{ toFun := fun tu => h (H (tu.1, toParameter h S tu.2)),
    continuous_toFun := h.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk ((toParameter h S).continuous.comp continuous_snd))),
    map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro u
    exact (congrArg h (H.map_zero_left (toParameter h S u))).trans (h.apply_symm_apply _)
  · intro u
    exact congrArg h (H.map_one_left (toParameter h S u))

theorem product_homotopy {n m : ℕ} (k : ℕ) (h : Board n m ≃ₜ X) :
    ∃ R : C(ambientImage h (good n m k), ambientImage h (skeleton n m k)),
      ContinuousMap.Homotopic (ContinuousMap.inclusion (image_subset h (good n m k)))
        ((ContinuousMap.inclusion (image_subset h (skeleton n m k))).comp R) := by
  obtain ⟨r, H⟩ := deformation n m k
  exact transport h _ _ r H

/-- A cycle in the ambient image of the good locus has an actual representative in
the ambient image of the skeleton, with the correctly signed boundary inside X. -/
theorem product_representative {n m : ℕ} (k j : ℕ) (h : Board n m ≃ₜ X)
    (c : Chain j E) (hgood : ChainIn (ambientImage h (good n m k)) c) (hc : IsCycle c) :
    ∃ a : Chain j E, ChainIn (ambientImage h (skeleton n m k)) a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a := by
  obtain ⟨R, H⟩ := product_homotopy k h
  exact W863DeformedSupport.representative_of_homotopy
    (image_subset h (good n m k)) (image_subset h (skeleton n m k)) R H j c hgood hc

end W863ProductTransport
