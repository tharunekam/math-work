import Mathlib

/-! Radial parametrization of a chamber cut out by signed projective line
covectors. The chosen positive ray representative is in the affine section
where the sum of covectors agrees with its value at the interior point. -/

namespace FourPointLines.ChamberEnvelope

open scoped BigOperators

variable {ι V : Type*}
variable [AddCommGroup V] [Module ℝ V]

noncomputable def score (h : ι → V →ₗ[ℝ] ℝ) (e v : V) (i : ι) : ℝ :=
  -(h i v) / h i e

def closedCell (h : ι → V →ₗ[ℝ] ℝ) (x : V) : Prop :=
  ∀ i, 0 ≤ h i x

def boundaryCell (h : ι → V →ₗ[ℝ] ℝ) (x : V) : Prop :=
  closedCell h x ∧ ∃ i, h i x = 0

variable (h : ι → V →ₗ[ℝ] ℝ) (e : V)

theorem exists_winner [Fintype ι] [Nonempty ι] (v : V) : ∃ i, ∀ j, score h e v j ≤ score h e v i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (score h e v) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

theorem winner_positive [Fintype ι] (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0)
    {v : V} (hv : v ≠ 0) (hs : (∑ j, h j v) = 0)
    {i : ι} (hi : ∀ j, score h e v j ≤ score h e v i) :
    0 < score h e v i := by
  classical
  by_contra! hn
  have nonneg (j : ι) : 0 ≤ h j v := by
    have hj := (div_le_iff₀ (he j)).mp ((hi j).trans hn)
    linarith
  apply hv
  apply sep
  intro j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonneg k)).mp hs j (Finset.mem_univ j)

theorem eval_on_ray (he : ∀ i, 0 < h i e) (v : V) (t : ℝ) (j : ι) :
    h j (e + t • v) = h j e * (1 - t * score h e v j) := by
  rw [map_add, map_smul]
  simp only [smul_eq_mul, score]
  field_simp [(he j).ne']
  ring

theorem closed_on_ray_iff (he : ∀ i, 0 < h i e)
    {v : V} {i : ι} (hi : ∀ j, score h e v j ≤ score h e v i)
    {t : ℝ} (ht : 0 ≤ t) :
    closedCell h (e + t • v) ↔ t * score h e v i ≤ 1 := by
  constructor
  · intro hc
    have hz := hc i
    rw [eval_on_ray h e he] at hz
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (he i)).mp hz)
  · intro hb j
    rw [eval_on_ray h e he]
    exact mul_nonneg (he j).le (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hi j) ht).trans hb))

theorem boundary_on_ray_iff (he : ∀ i, 0 < h i e)
    {v : V} {i : ι} (hi : ∀ j, score h e v j ≤ score h e v i)
    {t : ℝ} (ht : 0 ≤ t) :
    boundaryCell h (e + t • v) ↔ t * score h e v i = 1 := by
  constructor
  · rintro ⟨hc, j, hj⟩
    have hb := (closed_on_ray_iff h e he hi ht).mp hc
    rw [eval_on_ray h e he] at hj
    have hz := (mul_eq_zero.mp hj).resolve_left (he j).ne'
    have hj' := mul_le_mul_of_nonneg_left (hi j) ht
    linarith
  · intro hb
    refine ⟨(closed_on_ray_iff h e he hi ht).mpr hb.le, i, ?_⟩
    rw [eval_on_ray h e he, hb, sub_self, mul_zero]

theorem unique_boundary_parameter [Fintype ι] [Nonempty ι] (he : ∀ i, 0 < h i e)
    (sep : ∀ x, (∀ i, h i x = 0) → x = 0) {v : V}
    (hv : v ≠ 0) (hs : (∑ j, h j v) = 0) :
    ∃! t : ℝ, 0 < t ∧ boundaryCell h (e + t • v) := by
  obtain ⟨i, hi⟩ := exists_winner h e v
  have hpos := winner_positive h e he sep hv hs hi
  refine ⟨(score h e v i)⁻¹, ⟨inv_pos.mpr hpos, ?_⟩, ?_⟩
  · apply (boundary_on_ray_iff h e he hi (inv_pos.mpr hpos).le).mpr
    exact inv_mul_cancel₀ hpos.ne'
  · rintro t ⟨ht, hb⟩
    have eq := (boundary_on_ray_iff h e he hi ht.le).mp hb
    calc t = (t * score h e v i) * (score h e v i)⁻¹ := by field_simp
         _ = (score h e v i)⁻¹ := by rw [eq, one_mul]

theorem boundary_active_iff_winner (he : ∀ i, 0 < h i e)
    {v : V} {i : ι} (hi : ∀ j, score h e v j ≤ score h e v i)
    {t : ℝ} (ht : 0 < t) (hb : boundaryCell h (e + t • v)) (j : ι) :
    h j (e + t • v) = 0 ↔ score h e v j = score h e v i := by
  have hi' := (boundary_on_ray_iff h e he hi ht.le).mp hb
  rw [eval_on_ray h e he, mul_eq_zero]
  simp only [(he j).ne', false_or]
  constructor
  · intro eq
    apply (mul_left_cancel₀ ht.ne' : ∀ {a b : ℝ}, t*a = t*b → a=b)
    linarith
  · intro eq
    rw [eq, hi', sub_self]

end FourPointLines.ChamberEnvelope
