import W863ChartBall
import W863ChartTransport
import W863HolomorphicCharts
import W863ChartInverse

/-! Smooth supported fillings on a basis of neighborhoods of an arbitrary
registered smooth projective set. The chart parameter sets used in the
filling are actual convex balls inside the open domain. -/

namespace W863LocalFilling

open OMA.S_wp_hodge_conjecture W863SubtypeChains
open Set Filter Metric
open scoped Topology ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every smooth positive-dimensional rational cycle in the image of a
nonempty convex part of a smooth embedded chart bounds smoothly in that image.
Smoothness of the coordinate inverse follows from the immersion. -/
theorem on_chart {U B : Set P} {f : P → E} {h : E → P}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (inj : ∀ p ∈ U, Function.Injective (fderiv ℝ f p))
    (hh : ContinuousOn h (f '' U)) (left : ∀ p ∈ U, h (f p) = p)
    (sub : B ⊆ U) (conv : Convex ℝ B) (nonempty : B.Nonempty)
    (j : ℕ) (c : Chain (j+1) E) (inside : ChainIn (f '' B) c)
    (smooth : IsSmoothChain c) (cycle : IsCycle c) :
    ∃ b : Chain (j+2) E, ChainIn (f '' B) b ∧ IsSmoothChain b ∧ boundary (j+1) b = c := by
  obtain ⟨coord, param, cval, pval, inv⟩ :=
    W863ChartBall.restricted_maps sub hf.continuousOn hh left
  refine W863ChartTransport.filling coord param inv conv nonempty ?_ ?_ c inside smooth cycle
  · intro s hs
    exact W863ChartInverse.smooth_inverse_simplex ho hf inj hh left
      (includeSimplex _ (f '' B) s) (includeSimplex _ B (coord.comp s)) hs
      (fun t => image_mono sub (s t).property) (fun t => cval (s t))
  · intro s hs
    exact W863LocalExtension.smooth_of_comp_on_neighborhood
      (includeSimplex _ B s) (includeSimplex _ (f '' B) (param.comp s)) hs
      f ho hf (fun t => sub (s t).property) (fun t => pval (s t))

/-- Every relative neighborhood of every point contains a smaller relative
neighborhood in which all positive-dimensional smooth cycles bound smoothly.
One common neighborhood works for every degree and every cycle there. -/
theorem basis {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {N : Set (HSpace n)} (hN : N ∈ 𝓝[X] x) :
    ∃ Y ∈ 𝓝[X] x, Y ⊆ X ∩ N ∧ ∀ (j : ℕ) (c : Chain (j+1) (HSpace n)),
      ChainIn Y c → IsSmoothChain c → IsCycle c →
      ∃ b : Chain (j+2) (HSpace n), ChainIn Y b ∧ IsSmoothChain b ∧ boundary (j+1) b = c := by
  obtain ⟨U, V, z, h, lift, openV, hxV, image_eq, ch, left, inj⟩ := hX.2.2 x hx
  let f := fun p => projPt (z p)
  have hf : ContDiffOn ℝ ∞ f U := W863HolomorphicCharts.projected lift
  obtain ⟨p, r, hr, sub, near, inside⟩ :=
    W863ChartBall.choose_ball lift.1 openV hf.continuousOn image_eq ch left ⟨hx, hxV⟩ hN
  have hh : ContinuousOn h (f '' U) := by
    change ContinuousOn h ((fun p => projPt (z p)) '' U)
    rwa [image_eq]
  exact ⟨f '' ball p r, near, inside, on_chart lift.1 hf inj hh left sub
    (convex_ball p r) ⟨p, mem_ball_self hr⟩⟩

/-- On each of those neighborhoods the map from smooth to ordinary rational
singular homology is injective in every positive degree. -/
theorem comparison_basis {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {N : Set (HSpace n)} (hN : N ∈ 𝓝[X] x) :
    ∃ Y ∈ 𝓝[X] x, Y ⊆ X ∩ N ∧
      ∀ j : ℕ, Function.Injective (W863SmoothComparison.comparison (j+1) Y) := by
  obtain ⟨Y, near, sub, fill⟩ := basis hX hx hN
  refine ⟨Y, near, sub, fun j => (W863SmoothComparison.comparison_injective_iff _ Y).mpr ?_⟩
  intro c inside smooth cycle _
  exact fill j c inside smooth cycle

end W863LocalFilling
