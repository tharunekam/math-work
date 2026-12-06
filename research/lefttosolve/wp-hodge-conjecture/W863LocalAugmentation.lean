import W863AugmentedCone
import W863LocalFilling

/-! The same relative chart neighborhood works in every degree. In degree
zero a smooth supported filling exists exactly when the rational augmentation
vanishes. In positive degrees every smooth supported cycle there bounds. -/

namespace W863LocalAugmentation

open OMA.S_wp_hodge_conjecture W863AugmentedCone W863ChartTransport W863SubtypeChains
open Set Filter Metric
open scoped Topology ContDiff

section Topological

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

theorem augmentation_push (f : C(A, B)) (c : Chain 0 A) :
    augmentation B (push 0 f c) = augmentation A c := by
  have h : (augmentation B).comp (push 0 f) = augmentation A := by
    apply Finsupp.lhom_ext
    intro s q
    rw [LinearMap.comp_apply, push_single, augmentation_single, augmentation_single]
  exact DFunLike.congr_fun h c

theorem augmentation_include (X : Set A) (a : Chain 0 X) :
    augmentation A (includeChains 0 X a) = augmentation X a :=
  augmentation_push (⟨Subtype.val, continuous_subtype_val⟩ : C(X, A)) a

end Topological

section Retraction

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- No regularity of the coordinate map is needed in degree zero. Only the
return map must preserve smoothness of interval simplices. -/
theorem on_retract {X : Set E} {U : Set P} (f : C(X, U)) (g : C(U, X))
    (left : Function.LeftInverse g f) (conv : Convex ℝ U) (nonempty : U.Nonempty)
    (back : ∀ s : Simplex 1 U, IsSmoothSimplex (includeSimplex 1 U s) →
      IsSmoothSimplex (includeSimplex 1 X (g.comp s)))
    (c : Chain 0 E) (inside : ChainIn X c) :
    (∃ b : Chain 1 E, ChainIn X b ∧ IsSmoothChain b ∧ boundary 0 b = c) ↔
      augmentation E c = 0 := by
  constructor
  · rintro ⟨b, _, _, rfl⟩
    exact augmentation_boundary E b
  · intro hc
    obtain ⟨a, ha, _⟩ := (chainIn_iff_existsUnique 0 X c).mp inside
    subst c
    let z := push 0 f a
    have hz : augmentation P (includeChains 0 U z) = 0 :=
      (augmentation_include U z).trans
        ((augmentation_push f a).trans ((augmentation_include X a).symm.trans hc))
    obtain ⟨p, hp⟩ := nonempty
    obtain ⟨b, hb, hs, hd⟩ :=
      (smooth_filling_iff conv p hp (includeChains 0 U z) (inside_include U z)).mpr hz
    obtain ⟨v, hv, _⟩ := (chainIn_iff_existsUnique 1 U b).mp hb
    subst b
    have dv : boundary 0 v = z := includeChains_injective 0 U <|
      (DFunLike.congr_fun (boundary_includeChains 0 U) v).symm.trans hd
    refine ⟨includeChains 1 X (push 1 g v), inside_include X _, smooth_push g v hs back, ?_⟩
    calc
      _ = includeChains 0 X (boundary 0 (push 1 g v)) :=
        DFunLike.congr_fun (boundary_includeChains 0 X) _
      _ = includeChains 0 X (push 0 g z) := by rw [push_boundary, dv]
      _ = includeChains 0 X a := congrArg (includeChains 0 X) (retraction 0 f g left a)

theorem on_chart {U B : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContinuousOn h (f '' U)) (left : ∀ p ∈ U, h (f p) = p)
    (sub : B ⊆ U) (conv : Convex ℝ B) (nonempty : B.Nonempty)
    (c : Chain 0 E) (inside : ChainIn (f '' B) c) :
    (∃ b : Chain 1 E, ChainIn (f '' B) b ∧ IsSmoothChain b ∧ boundary 0 b = c) ↔
      augmentation E c = 0 := by
  obtain ⟨coord, param, _, pval, inv⟩ :=
    W863ChartBall.restricted_maps sub hf.continuousOn hh left
  refine on_retract coord param inv conv nonempty ?_ c inside
  intro s hs
  exact W863LocalExtension.smooth_of_comp_on_neighborhood
    (includeSimplex 1 B s) (includeSimplex 1 (f '' B) (param.comp s)) hs
    f ho hf (fun t => sub (s t).property) (fun t => pval (s t))

end Retraction

/-- A single smaller relative neighborhood satisfies both local filling statements. -/
theorem basis {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {N : Set (HSpace n)} (hN : N ∈ 𝓝[X] x) :
    ∃ Y ∈ 𝓝[X] x, Y ⊆ X ∩ N ∧
      (∀ c : Chain 0 (HSpace n), ChainIn Y c →
        ((∃ b : Chain 1 (HSpace n), ChainIn Y b ∧ IsSmoothChain b ∧ boundary 0 b = c) ↔
          augmentation (HSpace n) c = 0)) ∧
      (∀ (j : ℕ) (c : Chain (j+1) (HSpace n)), ChainIn Y c → IsSmoothChain c → IsCycle c →
        ∃ b : Chain (j+2) (HSpace n), ChainIn Y b ∧ IsSmoothChain b ∧ boundary (j+1) b = c) := by
  obtain ⟨U, V, z, h, lift, openV, hxV, image_eq, ch, left, inj⟩ := hX.2.2 x hx
  let f := fun p => projPt (z p)
  have hf : ContDiffOn ℝ ∞ f U := W863HolomorphicCharts.projected lift
  obtain ⟨p, r, hr, sub, near, inside⟩ :=
    W863ChartBall.choose_ball lift.1 openV hf.continuousOn image_eq ch left ⟨hx, hxV⟩ hN
  have hh : ContinuousOn h (f '' U) := by
    change ContinuousOn h ((fun p => projPt (z p)) '' U)
    rwa [image_eq]
  exact ⟨f '' ball p r, near, inside,
    on_chart lift.1 hf hh left sub (convex_ball p r) ⟨p, mem_ball_self hr⟩,
    W863LocalFilling.on_chart lift.1 hf inj hh left sub (convex_ball p r) ⟨p, mem_ball_self hr⟩⟩

/-- The smooth-to-continuous comparison is injective in all degrees on that
same neighborhood. The degree-zero case uses augmentation of the given filling. -/
theorem comparison_basis {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {N : Set (HSpace n)} (hN : N ∈ 𝓝[X] x) :
    ∃ Y ∈ 𝓝[X] x, Y ⊆ X ∩ N ∧
      ∀ j : ℕ, Function.Injective (W863SmoothComparison.comparison j Y) := by
  obtain ⟨Y, near, sub, zeroFill, positiveFill⟩ := basis hX hx hN
  refine ⟨Y, near, sub, fun j => (W863SmoothComparison.comparison_injective_iff j Y).mpr ?_⟩
  cases j with
  | zero =>
    rintro c inside _ _ ⟨b, _, hb⟩
    exact (zeroFill c inside).mpr (hb ▸ augmentation_boundary (HSpace n) b)
  | succ j =>
    intro c inside smooth cycle _
    exact positiveFill j c inside smooth cycle

end W863LocalAugmentation
