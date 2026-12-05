import FleetHelpers.SimplexCurvature
import Mathlib.Data.Finset.Lattice.Fold

namespace FleetHelpers.TemplateQuadraticForm

open Finset FleetHelpers.SimplexStationarity
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A signed perturbation supported on positive coordinates has some
strictly positive scale at which both signs remain feasible. -/
theorem feasible_scale (x h : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (supported : ∀ i, x i = 0 → h i = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ x i+t*h i ∧ 0 ≤ x i-t*h i := by
  classical
  let bound (i : I) : ℝ := if x i=0 then 1 else x i/(|h i|+1)
  let t := (univ : Finset I).inf' univ_nonempty bound
  have bp (i : I) : 0 < bound i := by
    by_cases zero : x i=0
    · simp [bound,zero]
    · simp only [bound,if_neg zero]
      exact div_pos (lt_of_le_of_ne (nn i) (Ne.symm zero)) (by linarith [abs_nonneg (h i)])
  have tp : 0 < t := (lt_inf'_iff _ _).mpr fun i _ => bp i
  refine ⟨t,tp,?_⟩
  intro i
  by_cases zero : x i=0
  · simp [zero,supported i zero]
  · have tb : t ≤ bound i := inf'_le bound (mem_univ i)
    have upper : t*(|h i|+1) ≤ x i := (le_div_iff₀ (by linarith [abs_nonneg (h i)])).mp
      (by simpa only [bound,if_neg zero] using tb)
    have absolute : |t*h i| ≤ x i := by
      rw [abs_mul,abs_of_pos tp]
      linarith only [upper,tp]
    obtain ⟨lo,hi⟩ := abs_le.mp absolute
    constructor <;> linarith

/-- Homogeneity removes the scale restriction on the support's tangent space. -/
theorem nonpositive_tangent (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x h : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = 1) (zero : ∑ i, h i = 0)
    (supp : ∀ i, x i = 0 → h i = 0)
    (maximal : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
      moment A y y y ≤ moment A x x x) : moment A h h x ≤ 0 := by
  obtain ⟨t,tp,legal⟩ := feasible_scale x h nn supp
  have scaled := SimplexCurvature.negative A s12 s23 x (fun i => t*h i) mass
    (by rw [← mul_sum,zero,mul_zero]) (fun i => (legal i).1) (fun i => (legal i).2) maximal
  have eq : moment A (fun i => t*h i) (fun i => t*h i) x = t^2*moment A h h x := by
    unfold moment
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun k _ => by ring
  rw [eq] at scaled
  by_contra! bad
  exact (not_lt_of_ge scaled) (mul_pos (pow_pos tp _) bad)

/-- On positive support the matrix D*11ᵀ-M is positive semidefinite, where
D is the maximizing score and M is the link averaged with weights x. This
formulation evaluates it directly on every real vector with that support. -/
theorem domination (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x y : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = 1) (supp : ∀ i, x i = 0 → y i = 0)
    (maximal : ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i) = 1 →
      moment A z z z ≤ moment A x x x) :
    moment A y y x ≤ (∑ i, y i)^2*moment A x x x := by
  let m := ∑ i, y i
  let D := moment A x x x
  let h (i : I) := y i-m*x i
  have zm : ∑ i, h i = 0 := by simp only [h,sum_sub_distrib,← mul_sum,mass,mul_one,m,sub_self]
  have sh (i : I) (zero : x i = 0) : h i = 0 := by simp [h,zero,supp i zero]
  have q := nonpositive_tangent A s12 s23 x h nn mass zm sh maximal
  have linear : moment A y x x = m*D := calc
    _ = ∑ i, y i*conditional A x i := by
      unfold moment conditional
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun k _ => by ring
    _ = (∑ i, y i)*D := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases zero : x i=0
      · simp only [supp i zero,zero_mul]
      · rw [conditional_eq A s12 s23 x nn mass maximal i (lt_of_le_of_ne (nn i) (Ne.symm zero))]
    _ = _ := rfl
  have swap : moment A x y x = moment A y x x := by
    unfold moment
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [s12 j i k]
    ring
  have expand : moment A h h x = moment A y y x -
      m*(moment A x y x+moment A y x x)+m^2*moment A x x x := by
    unfold moment
    simp only [h,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun k _ => by ring
  rw [expand,swap,linear] at q
  change moment A y y x ≤ m^2*D
  change moment A y y x-m*(m*D+m*D)+m^2*D ≤ 0 at q
  linarith only [q]

#print axioms domination
end FleetHelpers.TemplateQuadraticForm
