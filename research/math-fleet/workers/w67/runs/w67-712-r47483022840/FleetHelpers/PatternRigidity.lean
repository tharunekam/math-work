import FleetHelpers.SimplexStationarity

namespace FleetHelpers.PatternRigidity

open Finset FleetHelpers.SimplexStationarity
variable {I : Type*} [Fintype I]

def pairMean (w : I → ℝ) (g : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*g i j

private theorem marginal12 (w : I → ℝ) (mass : ∑ i, w i = 1) (g : I → I → ℝ) :
    moment (fun i j _ => g i j) w w w = pairMean w g := by
  unfold moment pairMean
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  calc
    _ = (w i*w j*g i j)*(∑ k, w k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [mass,mul_one]

private theorem marginal13 (w : I → ℝ) (mass : ∑ i, w i = 1) (g : I → I → ℝ) :
    moment (fun i _ k => g i k) w w w = pairMean w g := by
  rw [← marginal12 w mass g]
  unfold moment
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun k _ => by ring

private theorem marginal23 (w : I → ℝ) (mass : ∑ i, w i = 1) (g : I → I → ℝ) :
    moment (fun _ j k => g j k) w w w = pairMean w g := by
  rw [← marginal13 w mass g]
  unfold moment
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun k _ => by ring

/-- The three-pair union bound, with its exact pointwise nonnegative remainder. -/
theorem defect_identity (w : I → ℝ) (mass : ∑ i, w i = 1) (g : I → I → ℝ)
    (f : I → I → I → ℝ) :
    3*pairMean w g-moment f w w w =
      moment (fun i j k => g i j+g i k+g j k-f i j k) w w w := by
  calc
    _ = moment (fun i j _ => g i j) w w w + moment (fun i _ k => g i k) w w w +
        moment (fun _ j k => g j k) w w w - moment f w w w := by
      rw [marginal12 w mass g,marginal13 w mass g,marginal23 w mass g]
      ring
    _ = _ := by
      unfold moment
      simp only [← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun k _ => by ring

private theorem single_triple (p : I → I → I → ℝ) (hp : ∀ i j k, 0 ≤ p i j k) (u v z : I) :
    p u v z ≤ ∑ i, ∑ j, ∑ k, p i j k := calc
  _ ≤ ∑ k, p u v k := single_le_sum (fun k _ => hp u v k) (mem_univ z)
  _ ≤ ∑ j, ∑ k, p u j k :=
    single_le_sum (fun j _ => sum_nonneg fun k _ => hp u j k) (mem_univ v)
  _ ≤ _ := single_le_sum (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => hp i j k) (mem_univ u)

/-- If the pair uv is missing, the triple (u,v,u) witnesses a strictly
positive loss in the union bound. This also works when u=v. -/
theorem repeated_pair_gap (w : I → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (f : I → I → I → ℝ) (g : I → I → ℝ) (sym : ∀ i j, g i j = g j i)
    (gn : ∀ i j, 0 ≤ g i j) (cap : ∀ i j k, f i j k ≤ 1)
    (cover : ∀ i j k, f i j k ≤ g i j+g i k+g j k)
    (u v : I) (hole : g u v = 1) :
    (w u)^2*w v ≤ 3*pairMean w g-moment f w w w := by
  rw [defect_identity w mass g f]
  let p i j k := (w i*w j*w k)*(g i j+g i k+g j k-f i j k)
  have pn (i j k : I) : 0 ≤ p i j k :=
    mul_nonneg (mul_nonneg (mul_nonneg (nonneg i) (nonneg j)) (nonneg k)) (sub_nonneg.mpr (cover i j k))
  have two : 1 ≤ g u v+g u u+g v u-f u v u := by
    rw [← sym u v,hole]
    linarith only [gn u u,cap u v u]
  calc
    _ = (w u*w v*w u)*1 := by ring
    _ ≤ p u v u := mul_le_mul_of_nonneg_left two
      (mul_nonneg (mul_nonneg (nonneg u) (nonneg v)) (nonneg u))
    _ ≤ _ := single_triple p pn u v u

/-- Equality in the three-pair union bound precludes a missing pair between
any two positive-weight colours. -/
theorem no_hole_of_tight (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (f : I → I → I → ℝ) (g : I → I → ℝ) (sym : ∀ i j, g i j = g j i)
    (gn : ∀ i j, 0 ≤ g i j) (cap : ∀ i j k, f i j k ≤ 1)
    (cover : ∀ i j k, f i j k ≤ g i j+g i k+g j k)
    (tight : 3*pairMean w g = moment f w w w)
    (u v : I) (hu : 0 < w u) (hv : 0 < w v) : g u v ≠ 1 := by
  intro hole
  have bound := repeated_pair_gap w hn mass f g sym gn cap cover u v hole
  rw [tight,sub_self] at bound
  exact (not_lt_of_ge bound) (mul_pos (pow_pos hu _) hv)

#print axioms repeated_pair_gap
#print axioms no_hole_of_tight
end FleetHelpers.PatternRigidity
