import ChamberEnvelope

/-! The boundary of the normalized chamber is homeomorphic to the sphere of
directions in its affine section. Signed covectors are allowed to have any
finite index type. In homogeneous dimension three this gives the usual
circle parametrization without requiring choices of an affine chart at infinity. -/
namespace FourPointLines.ChamberEnvelope

open scoped BigOperators
noncomputable section

variable {ι V : Type*} [Fintype ι] [Nonempty ι]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (h : ι → V →ₗ[ℝ] ℝ) (e : V)

def height (x : V) : ℝ := ∑ i, h i x

abbrev Direction := {v : V // ‖v‖ = 1 ∧ height h v = 0}
abbrev Boundary := {x : V // boundaryCell h x ∧ height h x = height h e}

def peak (v : V) : ℝ := Finset.univ.sup' Finset.univ_nonempty (score h e v)

theorem peak_is_winner (v : V) :
    ∃ i, peak h e v = score h e v i ∧ ∀ j, score h e v j ≤ score h e v i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score h e v)
  exact ⟨i, hi, fun j => hi ▸ Finset.le_sup' _ (Finset.mem_univ j)⟩

theorem direction_peak_pos (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) (v : Direction h) :
    0 < peak h e v := by
  obtain ⟨i, hi, hmax⟩ := peak_is_winner h e v
  rw [hi]
  apply winner_positive h e he sep _ v.property.2 hmax
  intro hv
  simpa [hv] using v.property.1

omit [Nonempty ι] in
theorem boundary_ne_center (he : ∀ i, 0 < h i e) (x : Boundary h e) :
    x.val - e ≠ 0 := by
  obtain ⟨i, hi⟩ := x.property.1.2
  intro eq
  rw [sub_eq_zero.mp eq] at hi
  exact (he i).ne' hi

def toBoundary (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) (v : Direction h) : Boundary h e := by
  let t := (peak h e v)⁻¹
  have ht : 0 < t := inv_pos.mpr (direction_peak_pos h e he sep v)
  refine ⟨e + t • v.val, ?_, ?_⟩
  · obtain ⟨i, hi, hmax⟩ := peak_is_winner h e v
    apply (boundary_on_ray_iff h e he hmax ht.le).mpr
    rw [← hi]
    exact inv_mul_cancel₀ (direction_peak_pos h e he sep v).ne'
  · simp only [height, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change height h e + t * height h v.val = height h e
    rw [v.property.2, mul_zero, add_zero]

def toDirection (he : ∀ i, 0 < h i e) (x : Boundary h e) : Direction h := by
  let w := x.val - e
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (boundary_ne_center h e he x)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw]
  · simp only [height, map_smul, smul_eq_mul, ← Finset.mul_sum]
    suffices (∑ i, h i w) = 0 by rw [this, mul_zero]
    simp only [w, map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr x.property.2

theorem direction_boundary (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) (v : Direction h) :
    toDirection h e he (toBoundary h e he sep v) = v := by
  apply Subtype.ext
  let t := (peak h e v)⁻¹
  have ht : 0 < t := inv_pos.mpr (direction_peak_pos h e he sep v)
  change ‖e + t • v.val - e‖⁻¹ • (e + t • v.val - e) = v.val
  rw [add_sub_cancel_left, norm_smul_of_nonneg ht.le, v.property.1, mul_one,
    inv_smul_smul₀ ht.ne']

theorem boundary_direction (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) (x : Boundary h e) :
    toBoundary h e he sep (toDirection h e he x) = x := by
  let v := toDirection h e he x
  let t := ‖x.val - e‖
  have ht : 0 < t := norm_pos_iff.mpr (boundary_ne_center h e he x)
  have hx : e + t • v.val = x.val := by
    change e + t • t⁻¹ • (x.val - e) = x.val
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  obtain ⟨i, hi, hmax⟩ := peak_is_winner h e v
  have hbd : boundaryCell h (e + t • v.val) := hx ▸ x.property.1
  have hc := (boundary_on_ray_iff h e he hmax ht.le).mp hbd
  have ht' : (peak h e v.val)⁻¹ = t := by
    rw [← hi] at hc
    calc (peak h e v.val)⁻¹ = (t * peak h e v.val) * (peak h e v.val)⁻¹ := by rw [hc,one_mul]
         _ = t := by field_simp [(direction_peak_pos h e he sep v).ne']
  apply Subtype.ext
  change e + (peak h e v.val)⁻¹ • v.val = x.val
  rwa [ht']

theorem continuous_peak [FiniteDimensional ℝ V] :
    Continuous (peak h e) := by
  have hs (i : ι) : Continuous (fun v => score h e v i) :=
    (h i).continuous_of_finiteDimensional.neg.div_const (h i e)
  have hc := Continuous.finset_sup' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (fun i _ => hs i)
  convert hc using 1
  funext v
  simp only [peak, Finset.sup'_apply]

def sphereBoundaryHomeomorph [FiniteDimensional ℝ V] (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) : Direction h ≃ₜ Boundary h e where
  toFun := toBoundary h e he sep
  invFun := toDirection h e he
  left_inv := direction_boundary h e he sep
  right_inv := boundary_direction h e he sep
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hp : Continuous (fun v : Direction h => peak h e v.val) :=
      (continuous_peak h e).comp continuous_subtype_val
    exact continuous_const.add ((hp.inv₀ fun v => (direction_peak_pos h e he sep v).ne').smul
      continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hw : Continuous (fun x : Boundary h e => x.val - e) :=
      continuous_subtype_val.sub continuous_const
    exact (hw.norm.inv₀ fun x => norm_ne_zero_iff.mpr (boundary_ne_center h e he x)).smul hw

end
end FourPointLines.ChamberEnvelope
