import ChamberFrontier

/-! The directions in which a given wall is active form one connected set.
Opposite directions cannot belong to the same supporting wall. -/
namespace FourPointLines.ChamberEnvelope
open scoped BigOperators
noncomputable section
variable {ι V : Type*} [Fintype ι] [Nonempty ι]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (h : ι → V →ₗ[ℝ] ℝ) (e : V)

def faceDirections (J : Set ι) : Set V :=
  {v | ‖v‖ = 1 ∧ height h v = 0 ∧ ∀ i ∈ J, score h e v i = peak h e v}

def directionOf (x : V) : V := ‖x - e‖⁻¹ • (x - e)

theorem active_toBoundary (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) (v : Direction h) (j : ι) :
    h j (toBoundary h e he sep v).val = 0 ↔ score h e v.val j = peak h e v.val := by
  obtain ⟨i, hi, hmax⟩ := peak_is_winner h e v
  have hp := direction_peak_pos h e he sep v
  have hb := (toBoundary h e he sep v).property.1
  change h j (e + (peak h e v)⁻¹ • v.val) = 0 ↔ _
  rw [boundary_active_iff_winner h e he hmax (inv_pos.mpr hp) hb, hi]

theorem image_face_eq (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0)
    {J : Set ι} (hJ : J.Nonempty) :
    directionOf e '' faceSet h e J = faceDirections h e J := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hJ
    let b : Boundary h e := ⟨x, ⟨hx.2.1, i, hx.2.2 i hi⟩, hx.1⟩
    let d := toDirection h e he b
    refine ⟨d.property.1, d.property.2, ?_⟩
    intro j hj
    apply (active_toBoundary h e he sep d j).mp
    change h j (toBoundary h e he sep (toDirection h e he b)).val = 0
    rw [boundary_direction]
    exact hx.2.2 j hj
  · intro hv
    let d : Direction h := ⟨v, hv.1, hv.2.1⟩
    let b := toBoundary h e he sep d
    refine ⟨b.val, ⟨b.property.2, b.property.1.1, fun j hj =>
      (active_toBoundary h e he sep d j).mpr (hv.2.2 j hj)⟩, ?_⟩
    exact congrArg Subtype.val (direction_boundary h e he sep d)

theorem faceDirections_preconnected (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0)
    {J : Set ι} (hJ : J.Nonempty) : IsPreconnected (faceDirections h e J) := by
  rw [← image_face_eq h e he sep hJ]
  apply (faceSet_convex h e J).isPreconnected.image
  have hd : Continuous (fun x : V => x - e) := continuous_id.sub continuous_const
  apply (hd.norm.continuousOn.inv₀ ?_).smul hd.continuousOn
  intro x hx
  apply norm_ne_zero_iff.mpr
  intro hz
  obtain ⟨i, hi⟩ := hJ
  have hxi := hx.2.2 i hi
  rw [sub_eq_zero.mp hz] at hxi
  exact (he i).ne' hxi

theorem no_antipodal_face (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0)
    {J : Set ι} (hJ : J.Nonempty) {v : V} (hv : v ∈ faceDirections h e J) :
    -v ∉ faceDirections h e J := by
  intro hn
  obtain ⟨i, hi⟩ := hJ
  have hp := direction_peak_pos h e he sep (⟨v,hv.1,hv.2.1⟩ : Direction h)
  have hm := direction_peak_pos h e he sep (⟨-v,hn.1,hn.2.1⟩ : Direction h)
  change 0 < peak h e v at hp
  change 0 < peak h e (-v) at hm
  rw [← hv.2.2 i hi] at hp
  rw [← hn.2.2 i hi] at hm
  have hs : score h e (-v) i = - score h e v i := by simp [score, neg_div]
  linarith

theorem faceDirections_isClosed [FiniteDimensional ℝ V] (J : Set ι) :
    IsClosed (faceDirections h e J) := by
  have hs (i : ι) : Continuous (fun v => score h e v i) :=
    (h i).continuous_of_finiteDimensional.neg.div_const _
  have hh : Continuous (height h) := by
    unfold height
    fun_prop
  have eq : faceDirections h e J =
      {v : V | ‖v‖ = 1} ∩ {v : V | height h v = 0} ∩
        (⋂ i : J, {v : V | score h e v i.val = peak h e v}) := by
    ext v
    simp [faceDirections, and_assoc]
  rw [eq]
  exact ((isClosed_eq continuous_norm continuous_const).inter (isClosed_eq hh continuous_const)).inter
    (isClosed_iInter fun i => isClosed_eq (hs i.val) (continuous_peak h e))

end
end FourPointLines.ChamberEnvelope
