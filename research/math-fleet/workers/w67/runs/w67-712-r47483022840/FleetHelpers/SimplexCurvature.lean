import FleetHelpers.SimplexStationarity

namespace FleetHelpers.SimplexCurvature

open Finset FleetHelpers.SimplexStationarity

variable {I : Type*} [Fintype I]

private theorem swap12 (A : I → I → I → ℝ) (ss : ∀ i j k, A i j k = A j i k)
    (x y z : I → ℝ) : moment A x y z = moment A y x z := by
  unfold moment
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [ss j i k]
  ring

private theorem swap23 (A : I → I → I → ℝ) (ss : ∀ i j k, A i j k = A i k j)
    (x y z : I → ℝ) : moment A x y z = moment A x z y := by
  unfold moment
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [ss i k j]
  ring

/-- The normalized central difference of a cubic is exactly its quadratic
term. This holds at finite step size. -/
theorem central (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x h : I → ℝ) :
    moment A (x+h) (x+h) (x+h) + moment A (x-h) (x-h) (x-h) =
      2*moment A x x x+6*moment A h h x := by
  have expanded :
      moment A (x+h) (x+h) (x+h) + moment A (x-h) (x-h) (x-h) =
      2*moment A x x x+2*(moment A h h x+moment A h x h+moment A x h h) := by
    unfold moment
    simp only [Pi.add_apply,Pi.sub_apply,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun k _ => by ring
  rw [expanded,swap12 A s12 x h h,swap23 A s23 h x h]
  ring

/-- Every two-sided feasible zero-mass direction has nonpositive quadratic
variation at a simplex maximum. Coordinates outside the support may vanish. -/
theorem negative (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x h : I → ℝ) (mass : ∑ i, x i = 1)
    (zero : ∑ i, h i = 0) (plus : ∀ i, 0 ≤ x i+h i) (minus : ∀ i, 0 ≤ x i-h i)
    (maximal : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
      moment A y y y ≤ moment A x x x) : moment A h h x ≤ 0 := by
  have p := maximal (x+h) plus (by simp only [Pi.add_apply,sum_add_distrib,mass,zero,add_zero])
  have m := maximal (x-h) minus (by simp only [Pi.sub_apply,sum_sub_distrib,mass,zero,sub_zero])
  linarith only [p,m,central A s12 s23 x h]

def pairSlice (A : I → I → I → ℝ) (x : I → ℝ) (u v : I) : ℝ :=
  ∑ k, x k*A u v k

private noncomputable def dir (u v i : I) : ℝ := by
  classical
  exact (if i=u then 1 else 0)-(if i=v then 1 else 0)

private theorem dir_sum (u v : I) (f : I → ℝ) :
    (∑ i, dir u v i*f i) = f u-f v := by
  classical
  simp [dir,sub_mul,ite_mul,sum_sub_distrib]

private theorem pair_formula (A : I → I → I → ℝ) (x : I → ℝ) (u v : I) (t : ℝ) :
    moment A (fun i => t*dir u v i) (fun i => t*dir u v i) x =
    t^2*(pairSlice A x u u-pairSlice A x u v-(pairSlice A x v u-pairSlice A x v v)) := by
  calc
    _ = t^2*(∑ i, dir u v i*(∑ j, dir u v j*pairSlice A x i j)) := by
      unfold moment pairSlice
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp only [dir_sum]

/-- The averaged pair codegree is at least the mean of both repeated-colour
codegrees for every two positive-support colours of a maximizing template. -/
theorem pair_inequality (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x : I → ℝ) (xn : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = 1) (maximal : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
      moment A y y y ≤ moment A x x x) (u v : I) (hu : 0 < x u) (hv : 0 < x v) :
    pairSlice A x u u+pairSlice A x v v ≤ 2*pairSlice A x u v := by
  classical
  by_cases same : u=v
  · subst v
    linarith
  let t := min (x u) (x v)
  let h (i : I) := t*dir u v i
  have tp : 0 < t := lt_min hu hv
  have tu : t ≤ x u := min_le_left _ _
  have tv : t ≤ x v := min_le_right _ _
  have zm : ∑ i, h i = 0 := by simp [h,← mul_sum,dir,sum_sub_distrib]
  have admissible (i : I) : 0 ≤ x i+h i ∧ 0 ≤ x i-h i := by
    by_cases ia : i=u
    · subst i
      have fixed : h u = t := by simp [h,dir,same]
      rw [fixed]
      exact ⟨add_nonneg (xn u) tp.le,sub_nonneg.mpr tu⟩
    by_cases ib : i=v
    · subst i
      have fixed : h v = -t := by simp [h,dir,same.symm]
      rw [fixed]
      constructor <;> linarith
    · simpa [h,dir,ia,ib] using xn i
  have curvature := negative A s12 s23 x h mass zm (fun i => (admissible i).1)
    (fun i => (admissible i).2) maximal
  change moment A (fun i => t*dir u v i) (fun i => t*dir u v i) x ≤ 0 at curvature
  rw [pair_formula] at curvature
  have reverse : pairSlice A x v u = pairSlice A x u v := by
    unfold pairSlice
    exact sum_congr rfl fun k _ => by rw [s12 v u k]
  rw [reverse] at curvature
  by_contra! fail
  have positive : 0 < pairSlice A x u u-pairSlice A x u v-(pairSlice A x u v-pairSlice A x v v) := by
    linarith only [fail]
  exact (not_lt_of_ge curvature) (mul_pos (pow_pos tp _) positive)

#print axioms negative
#print axioms pair_inequality
end FleetHelpers.SimplexCurvature
