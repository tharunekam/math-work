import W863QuadraticRemainder
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! Nearest points to a smooth neighborhood retract. Fermat's theorem
annihilates the first-order tangent term. A uniform quadratic remainder
then bounds the normal component of each chord, giving uniqueness and a
two-Lipschitz estimate for nearest points sufficiently close to the set. -/
namespace W863NearestPoints

open Set Filter Metric
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}

/-- Distance minimization in the ambient inner-product norm. -/
def Nearest (X : Set E) (u x : E) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, dist u x ≤ dist u y

omit [InnerProductSpace ℝ E] in
theorem exists_nearest (compact : IsCompact X) (nonempty : X.Nonempty) (u : E) :
    ∃ x, Nearest X u x := by
  obtain ⟨x, hx, distance⟩ := compact.exists_infDist_eq_dist nonempty u
  exact ⟨x, hx, fun y hy => distance.symm.le.trans (infDist_le_dist_of_mem hy)⟩

theorem normal {u x : E} {r : E → E} {D : E →L[ℝ] E}
    (minimizes : Nearest X u x) (fixes : r x = x) (nearby : ∀ᶠ z in 𝓝 x, r z ∈ X)
    (derivative : HasFDerivAt r D x) (v : E) : ⟪u-x, D v⟫_ℝ = 0 := by
  have minimum : IsLocalMin (fun z => ‖r z - u‖ ^ 2) x := by
    filter_upwards [nearby] with z hz
    have d := minimizes.2 _ hz
    rw [dist_comm u x, dist_comm u (r z), dist_eq_norm, dist_eq_norm] at d
    rw [fixes]
    exact pow_le_pow_left₀ (norm_nonneg _) d 2
  have zero := minimum.hasFDerivAt_eq_zero ((derivative.sub_const u).norm_sq)
  have value := DFunLike.congr_fun zero v
  have twice : 2 * ⟪x-u, D v⟫_ℝ = 0 := by
    simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, two_nsmul, two_smul, two_mul, fixes] using value
  rw [inner_sub_left] at twice ⊢
  linarith

theorem normal_chord {u x y : E} {D : E →L[ℝ] E} {C : ℝ}
    (normalAt : ∀ v, ⟪u-x, D v⟫_ℝ = 0)
    (error : ‖y-x-D (y-x)‖ ≤ C * ‖y-x‖^2) :
    ⟪u-x,y-x⟫_ℝ ≤ (‖u-x‖ * C) * ‖y-x‖^2 := by
  calc
    ⟪u-x,y-x⟫_ℝ = ⟪u-x,y-x-D (y-x)⟫_ℝ := by
      symm
      rw [inner_sub_right, normalAt, sub_zero]
    _ ≤ ‖u-x‖ * ‖y-x-D (y-x)‖ := real_inner_le_norm _ _
    _ ≤ ‖u-x‖ * (C * ‖y-x‖^2) := mul_le_mul_of_nonneg_left error (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- For two nearest points sufficiently close to their query points,
the chord bounds give a two-Lipschitz estimate. Equal query points
therefore have equal nearest points. -/
theorem distance_le_twice {u v x y : E}
    (first : ⟪u-x,y-x⟫_ℝ ≤ (1/4 : ℝ) * ‖y-x‖^2)
    (second : ⟪v-y,x-y⟫_ℝ ≤ (1/4 : ℝ) * ‖x-y‖^2) :
    dist x y ≤ 2 * dist u v := by
  rw [norm_sub_rev y x] at first
  rw [dist_eq_norm, dist_eq_norm]
  by_cases equal : x = y
  · subst y
    simp
  have pos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr equal)
  have decomposition : u-v = (u-x) + (x-y) - (v-y) := by abel
  have reverseChord : y-x = -(x-y) := by abel
  have identity : ⟪u-v,x-y⟫_ℝ =
      -⟪u-x,y-x⟫_ℝ + ‖x-y‖^2 - ⟪v-y,x-y⟫_ℝ := by
    rw [decomposition, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
      reverseChord, inner_neg_right, neg_neg]
  have cauchy := real_inner_le_norm (u-v) (x-y)
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [first, second, identity, cauchy]

/-- A compact nonempty smooth neighborhood retract has positive reach.
The chosen nearest-point map has a global distance estimate on one open
tube. Outside the tube only minimization is asserted. -/
theorem tube_projection [FiniteDimensional ℝ E] (compact : IsCompact X) (nonempty : X.Nonempty)
    {r : E → E} (smooth : ContDiff ℝ 2 r) (fixes : ∀ x ∈ X, r x = x)
    {U : Set E} (openU : IsOpen U) (inside : X ⊆ U) (maps : MapsTo r U X) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : E → E,
      (∀ u, Nearest X u (p u)) ∧ (∀ x ∈ X, p x = x) ∧
      (∀ u, infDist u X < δ → ∀ x, Nearest X u x ↔ x = p u) ∧
      ∀ u v, infDist u X < δ → infDist v X < δ → dist (p u) (p v) ≤ 2 * dist u v := by
  classical
  obtain ⟨radius, contains⟩ := compact.isBounded.subset_closedBall (0 : E)
  obtain ⟨C, positive, taylor⟩ := W863QuadraticRemainder.closedBall r smooth (0 : E) radius
  let δ := (1/4 : ℝ) / C
  have positiveδ : 0 < δ := div_pos (by norm_num) positive
  have exact_distance (u x : E) (h : Nearest X u x) : dist u x = infDist u X := by
    obtain ⟨y,hy,he⟩ := compact.exists_infDist_eq_dist nonempty u
    exact le_antisymm ((h.2 y hy).trans he.symm.le) (infDist_le_dist_of_mem h.1)
  have estimate (u x y : E) (h : Nearest X u x) (hy : y ∈ X) (near : infDist u X < δ) :
      ⟪u-x,y-x⟫_ℝ ≤ (1/4 : ℝ) * ‖y-x‖^2 := by
    have localMap : ∀ᶠ z in 𝓝 x, r z ∈ X := by
      filter_upwards [openU.mem_nhds (inside h.1)] with z hz
      exact maps hz
    have derivative := (smooth.differentiable (by decide) x).hasFDerivAt
    have normalAt := normal h (fixes x h.1) localMap derivative
    have error := taylor x (contains h.1) y (contains hy)
    rw [fixes x h.1, fixes y hy] at error
    have size : ‖u-x‖ * C ≤ 1/4 := by
      apply (le_div_iff₀ positive).mp
      rw [← dist_eq_norm, exact_distance u x h]
      exact near.le
    exact (normal_chord normalAt error).trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))
  choose p hp using fun u => exists_nearest compact nonempty u
  refine ⟨δ, positiveδ, p, hp, ?_, ?_, ?_⟩
  · intro x hx
    apply dist_eq_zero.mp
    rw [dist_comm, exact_distance x (p x) (hp x), infDist_zero_of_mem hx]
  · intro u near x
    constructor
    · intro hx
      have close := distance_le_twice (estimate u x (p u) hx (hp u).1 near)
        (estimate u (p u) x (hp u) hx.1 near)
      apply dist_eq_zero.mp
      exact le_antisymm (by simpa only [dist_self, mul_zero] using close) dist_nonneg
    · rintro rfl
      exact hp u
  · intro u v hu hv
    exact distance_le_twice (estimate u (p u) (p v) (hp u) (hp v).1 hu)
      (estimate v (p v) (p u) (hp v) (hp u).1 hv)

end W863NearestPoints
