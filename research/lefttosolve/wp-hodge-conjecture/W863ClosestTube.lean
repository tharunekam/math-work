import W863ProjectiveNearest
import W863TubeExtension

/-! A single continuous map on the registered matrix space gives the unique
nearest projector near the variety. The tube uses the registered distance.
The minimizing formula uses the squared Euclidean distance on real matrix
coordinates and the same polynomial equations for every query. -/

namespace W863ClosestTube

open OMA.S_wp_hodge_conjecture W863ProjectiveEuclidean W863ProjectiveNearest
open W863RealEquations Metric

/-- The common real zero set in the actual matrix coordinates. -/
def equationLocus {n : ℕ} (P : Finset (MvPolynomial (Index n) ℝ)) : Set (HSpace n) :=
  {A | ∀ f ∈ P, MvPolynomial.eval (realCoordinates A) f = 0}

theorem exists_retraction_controlled {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ R : C(HSpace n, HSpace n), ∃ δ : ℝ,
      0 < δ ∧ X = equationLocus P ∧ (∀ x ∈ X, R x = x) ∧
      (∀ x ∈ X, ∀ y, dist y x < δ → R y ∈ X ∧
        ∀ B, B = R y ↔ B ∈ equationLocus P ∧
          ∀ C ∈ equationLocus P, squaredDistance y B ≤ squaredDistance y C) ∧
      ∀ A B, (∃ x ∈ X, dist A x < δ) → (∃ x ∈ X, dist B x < δ) →
        dist (e n (R A)) (e n (R B)) ≤ 2 * dist (e n A) (e n B) := by
  obtain ⟨P, t, ht, p, locus, member, fixed, minimum, lip⟩ := W863ProjectiveNearest.graph hX
  have forward : UniformContinuous (fun A : HSpace n => e n A) :=
    (e n).toContinuousLinearMap.uniformContinuous
  have inverse : UniformContinuous (fun z : Ambient n => (e n).symm z) :=
    (e n).symm.toContinuousLinearMap.uniformContinuous
  obtain ⟨r, hr, control⟩ := Metric.uniformContinuous_iff.mp forward t ht
  have eligible (A : HSpace n) (ha : infDist A X < r) :
      ∃ C ∈ X, squaredDistance A C < t ^ 2 := by
    obtain ⟨C, hC, close⟩ := (infDist_lt_iff hX.2.1.nonempty).mp ha
    exact ⟨C, hC, (squaredDistance_eq A C).trans_lt
      ((sq_lt_sq₀ dist_nonneg ht.le).mpr (control close))⟩
  have continuous : ContinuousOn p {A | infDist A X < r} := by
    apply Metric.continuousOn_iff.mpr
    intro A hA ε hε
    obtain ⟨a, ha, back⟩ := Metric.uniformContinuous_iff.mp inverse ε hε
    obtain ⟨b, hb, front⟩ := Metric.uniformContinuous_iff.mp forward (a / 2) (half_pos ha)
    refine ⟨b, hb, ?_⟩
    intro B hB close
    have step : 2 * dist (e n B) (e n A) < a := by linarith [front close]
    have near := (lip B A (eligible B hB) (eligible A hA)).trans_lt step
    simpa only [(e n).symm_apply_apply] using back near
  obtain ⟨R, agree⟩ := W863TubeExtension.extend X hr p continuous
  have third : 0 < r / 3 := by linarith
  refine ⟨P, R, r / 3, third, ?_, ?_, ?_, ?_⟩
  · ext A
    exact locus A
  · intro x hx
    have close : infDist x X ≤ r / 3 := by
      rw [infDist_zero_of_mem hx]
      exact third.le
    exact (agree x close).trans (fixed x hx)
  · intro x hx y close
    have short : infDist y X < r / 3 := (infDist_le_dist_of_mem hx).trans_lt close
    have near : infDist y X < r := by linarith
    rw [agree y short.le]
    exact ⟨member y, minimum y (eligible y near)⟩
  · rintro A B ⟨x,hx,hA⟩ ⟨y,hy,hB⟩
    have nearA : infDist A X < r / 3 := (infDist_le_dist_of_mem hx).trans_lt hA
    have nearB : infDist B X < r / 3 := (infDist_le_dist_of_mem hy).trans_lt hB
    rw [agree A nearA.le, agree B nearB.le]
    exact lip A B (eligible A (by linarith)) (eligible B (by linarith))

theorem exists_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ R : C(HSpace n, HSpace n), ∃ δ : ℝ,
      0 < δ ∧ X = equationLocus P ∧ (∀ x ∈ X, R x = x) ∧
      ∀ x ∈ X, ∀ y, dist y x < δ → R y ∈ X ∧
        ∀ B, B = R y ↔ B ∈ equationLocus P ∧
          ∀ C ∈ equationLocus P, squaredDistance y B ≤ squaredDistance y C := by
  obtain ⟨P,R,δ,hδ,locus,fixed,minimizes,_⟩ := exists_retraction_controlled hX
  exact ⟨P,R,δ,hδ,locus,fixed,minimizes⟩

end W863ClosestTube
