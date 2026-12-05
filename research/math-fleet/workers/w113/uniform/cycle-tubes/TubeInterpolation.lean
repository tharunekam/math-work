import AnchorRadius
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace VegaTube

variable {V : Type*} [Fintype V]

/-- Interpolate two capacity vectors or two selectors with the same parameter. -/
noncomputable def mix (t : ℝ) (x y : V → ℝ) (i : V) : ℝ :=
  (1 - t) * x i + t * y i

/-- Quadratic interpolation from the two endpoint energies and their mixed energy.
The coefficients here and in the radius are unordered costs. -/
noncomputable def bernstein (t c₀ cₘ c₁ : ℝ) : ℝ :=
  (1-t)^2*c₀ + 2*t*(1-t)*cₘ + t^2*c₁

theorem mix_mass (t m : ℝ) (x y : V → ℝ) (hx : (∑ i,x i) = m) (hy : (∑ i,y i) = m) :
    (∑ i, mix t x y i) = m := by
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum,hx,hy]
  ring

theorem mix_box (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (c₀ c₁ x₀ x₁ : V → ℝ)
    (h₀ : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ c₀ i) (h₁ : ∀ i, 0 ≤ x₁ i ∧ x₁ i ≤ c₁ i)
    (i : V) : 0 ≤ mix t x₀ x₁ i ∧ mix t x₀ x₁ i ≤ mix t c₀ c₁ i := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  exact ⟨add_nonneg (mul_nonneg h (h₀ i).1) (mul_nonneg ht (h₁ i).1),
    add_le_add (mul_le_mul_of_nonneg_left (h₀ i).2 h) (mul_le_mul_of_nonneg_left (h₁ i).2 ht)⟩

private theorem scale_form (A : V → V → Prop) [DecidableRel A] (a b : ℝ) (x y : V → ℝ) :
    VegaTransport.form A (fun i => a * x i) (fun i => b * y i) =
      (a*b) * VegaTransport.form A x y := by
  unfold VegaTransport.form
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : A i j
  · simp only [if_pos h]
    ring
  · simp only [if_neg h,mul_zero]

theorem symmetric_form (A : V → V → Prop) [DecidableRel A] (hA : Symmetric A) (x y : V → ℝ) :
    VegaTransport.form A x y = VegaTransport.form A y x := by
  calc
    _ = ∑ j, ∑ i, if A i j then x i * y j else 0 := Finset.sum_comm
    _ = _ := by
      unfold VegaTransport.form
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : A i j
      · rw [if_pos h,if_pos (hA h),mul_comm]
      · rw [if_neg h,if_neg (fun h' : A j i => h (hA h'))]

theorem mix_energy (A : V → V → Prop) [DecidableRel A] (hA : Symmetric A)
    (t : ℝ) (x y : V → ℝ) :
    VegaTransport.form A (mix t x y) (mix t x y) / 2 =
      bernstein t (VegaTransport.form A x x / 2) (VegaTransport.form A x y / 2)
        (VegaTransport.form A y y / 2) := by
  have eq : mix t x y = (fun i => (1-t)*x i) + (fun i => t*y i) := rfl
  rw [eq,VegaTransport.form_expand]
  simp only [scale_form,bernstein]
  rw [symmetric_form A hA y x]
  ring

/-- A closed real tube around a segment of feasible halves, valid for any
symmetric finite adjacency and every normalized nonnegative target capacity. -/
theorem sparse_half_in_tube (A : V → V → Prop) [DecidableRel A] (hA : Symmetric A)
    (c₀ c₁ x₀ x₁ w : V → ℝ) (t q₀ qₘ q₁ : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (cm₀ : (∑ i,c₀ i) = 1) (cm₁ : (∑ i,c₁ i) = 1)
    (box₀ : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ c₀ i) (box₁ : ∀ i, 0 ≤ x₁ i ∧ x₁ i ≤ c₁ i)
    (hm₀ : (∑ i,x₀ i) = 1/2) (hm₁ : (∑ i,x₁ i) = 1/2)
    (hq₀ : VegaTransport.form A x₀ x₀ / 2 = q₀)
    (hqₘ : VegaTransport.form A x₀ x₁ / 2 = qₘ)
    (hq₁ : VegaTransport.form A x₁ x₁ / 2 = q₁)
    (w0 : ∀ i, 0 ≤ w i) (wm : (∑ i,w i) = 1)
    (hd : (∑ i, |mix t c₀ c₁ i - w i|) ≤ 4*(1/50 - bernstein t q₀ qₘ q₁)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i,s i) = 1/2 ∧
      VegaTransport.form A s s ≤ 1/25 := by
  have fit := mix_box t ht ht' c₀ c₁ x₀ x₁ box₀ box₁
  have mass := mix_mass t (1/2) x₀ x₁ hm₀ hm₁
  have cmass := mix_mass t 1 c₀ c₁ cm₀ cm₁
  have energy := mix_energy A hA t x₀ x₁
  rw [hq₀,hqₘ,hq₁] at energy
  obtain ⟨s,hs,hm,hcost⟩ := VegaTransport.transfer A (mix t x₀ x₁) w
    (fun i => (fit i).1) w0 mass wm
  have loss := VegaTransport.deficit_le_half_l1 (mix t c₀ c₁) w (mix t x₀ x₁)
    (fun i => (fit i).2) cmass wm
  exact ⟨s,hs,hm,by linarith only [energy,hcost,loss,hd]⟩

/-- The coordinate of a point in a nondegenerate closed interval lies in the unit interval. -/
theorem interval_parameter {a b t : ℝ} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) :
    0 ≤ (t-a)/(b-a) ∧ (t-a)/(b-a) ≤ 1 := by
  have hp := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ha) hp.le,(div_le_one hp).mpr (sub_le_sub_right hb a)⟩

/-- Interpolation between two points of a fixed affine ray recovers its global center. -/
theorem mix_subsegment (a b t : ℝ) (hab : a < b) (x y : V → ℝ) :
    mix ((t-a)/(b-a)) (mix a x y) (mix b x y) = mix t x y := by
  funext i
  have h : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold mix
  field_simp [h] <;> ring

/-- Convert interval Bernstein data to a global power-basis quadratic. The mixed
coefficient is the polarization of the quadratic at a and b. -/
theorem bernstein_quadratic_subsegment (a b t c₀ c₁ c₂ : ℝ) (hab : a < b) :
    bernstein ((t-a)/(b-a)) (c₀+c₁*a+c₂*a^2)
      (c₀+c₁*(a+b)/2+c₂*a*b) (c₀+c₁*b+c₂*b^2) = c₀+c₁*t+c₂*t^2 := by
  have h : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold bernstein
  field_simp [h] <;> ring

end VegaTube
#print axioms VegaTube.mix_energy
#print axioms VegaTube.sparse_half_in_tube
#print axioms VegaTube.mix_subsegment
#print axioms VegaTube.bernstein_quadratic_subsegment
