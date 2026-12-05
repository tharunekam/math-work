import FleetHelpers.TemplateQuadraticForm

namespace FleetHelpers.TemplatePrincipalMinor

open Finset FleetHelpers.SimplexStationarity FleetHelpers.SimplexCurvature
variable {I : Type*} [Fintype I] [Nonempty I]

private noncomputable def vector (u v : I) (a b : ℝ) (i : I) : ℝ := by
  classical
  exact (if i=u then a else 0)+(if i=v then b else 0)

private theorem weighted_pair (u v : I) (a b : ℝ) (f : I → ℝ) :
    (∑ i, vector u v a b i*f i) = a*f u+b*f v := by
  classical
  simp [vector,add_mul,ite_mul,sum_add_distrib]

private theorem evaluate (A : I → I → I → ℝ) (sym : ∀ i j k, A i j k = A j i k)
    (x : I → ℝ) (u v : I) (a b : ℝ) :
    moment A (vector u v a b) (vector u v a b) x =
      a^2*pairSlice A x u u+2*a*b*pairSlice A x u v+b^2*pairSlice A x v v := by
  have swap : pairSlice A x v u = pairSlice A x u v := by
    unfold pairSlice
    exact sum_congr rfl fun k _ => by rw [sym v u k]
  calc
    _ = ∑ i, vector u v a b i*(∑ j, vector u v a b j*pairSlice A x i j) := by
      unfold moment pairSlice
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp only [weighted_pair,swap]; ring

/-- A scalar proof of the two-by-two principal minor condition, including
both possible zero diagonals. -/
theorem determinant {a b c : ℝ} (positive : ∀ s t : ℝ, 0 ≤ a*s^2+2*b*s*t+c*t^2) :
    b^2 ≤ a*c := by
  have an : 0 ≤ a := by simpa using positive 1 0
  have cn : 0 ≤ c := by simpa using positive 0 1
  by_contra! fail
  by_cases ap : 0 < a
  · nlinarith only [positive (-b) a,mul_pos ap (sub_pos.mpr fail)]
  · have az := le_antisymm (le_of_not_gt ap) an
    subst a
    by_cases cp : 0 < c
    · nlinarith only [positive c (-b),mul_pos cp (sub_pos.mpr fail)]
    · have cz := le_antisymm (le_of_not_gt cp) cn
      subst c
      nlinarith only [positive 1 (-b),fail]

/-- A joint necessary constraint on the weighted mixed and repeated slots
of every pair of positive colours at an arbitrary simplex maximizer. -/
theorem two_by_two (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = 1) (maximal : ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i) = 1 →
      moment A z z z ≤ moment A x x x) (u v : I) (hu : 0 < x u) (hv : 0 < x v) :
    (moment A x x x-pairSlice A x u v)^2 ≤
      (moment A x x x-pairSlice A x u u)*(moment A x x x-pairSlice A x v v) := by
  apply determinant
  intro a b
  classical
  have support (i : I) (hi : x i = 0) : vector u v a b i = 0 := by
    have iu : i ≠ u := by rintro rfl; exact hu.ne' hi
    have iv : i ≠ v := by rintro rfl; exact hv.ne' hi
    simp [vector,iu,iv]
  have am : (∑ i, vector u v a b i) = a+b := by simp [vector,sum_add_distrib]
  have ineq := TemplateQuadraticForm.domination A s12 s23 x (vector u v a b) nn mass support maximal
  rw [am,evaluate A s12] at ineq
  linarith only [ineq]

#print axioms determinant
#print axioms two_by_two
end FleetHelpers.TemplatePrincipalMinor
