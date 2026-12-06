import W863CommonDegree
import W863PrismCylinder
import W863PrismSupport
import W863SmoothRepresentatives

/-! A smooth projective set has the same rational homology whether its simplices
are continuous or admit the registered smooth ambient extensions. One Bernstein
degree works on a chain and a chosen filling. The prism stays in the set even
though its straight-line interpolation takes place in the ambient vector space. -/

namespace W863GlobalSmoothing

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863Bernstein W863BernsteinChains W863CommonDegree W863PrismCoordinates
open W863PrismCylinder W863PrismTransport W863PrismSupport
open W863SmoothComparison W863SingularClasses
open scoped ContDiff

variable {n j : ℕ} {X : Set (HSpace n)}

theorem endpoint_zero {m : ℕ} (hm : 0 < m) (R : C(HSpace n,HSpace n))
    (fixed : ∀ x ∈ X, R x = x) (c : Chain j (HSpace n)) (hx : ChainIn X c) :
    endpoint (SSet.ι₀ ≫ cylinder hm R R.continuous) j c = c := by
  classical
  apply agree_on_support _ (LinearMap.id : Chain j (HSpace n) →ₗ[ℚ] Chain j (HSpace n)) c
  intro s hs
  rw [endpoint_single, zero_simplex, LinearMap.id_apply]
  have he : R.comp s = s := ContinuousMap.ext fun t =>
    fixed (s t) (hx s (Finsupp.mem_support_iff.mp hs) t)
  rw [he]

theorem endpoint_one {m : ℕ} (hm : 0 < m) (R : C(HSpace n,HSpace n))
    (c : Chain j (HSpace n)) :
    endpoint (SSet.ι₁ ≫ cylinder hm R R.continuous) j c = image j hm R c := by
  classical
  apply agree_on_support
  intro s _
  rw [endpoint_single, one_simplex, image_single]

/-- For a continuous cycle the correction is supported. When the original
cycle is smooth the very same correction is smooth. -/
theorem supported_prism (N : ℕ) (R : C(HSpace n,HSpace n)) (hR : ContDiff ℝ ∞ R)
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (tube : ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
      ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (c : Chain j (HSpace n)) (hx : ChainIn X c) (hz : IsCycle c) (close : Close N δ c) :
    ∃ P : Chain (j+1) (HSpace n), ChainIn X P ∧ (IsSmoothChain c → IsSmoothChain P) ∧
      boundary j P = c - image j (Nat.zero_lt_succ N) R c := by
  let hm := Nat.zero_lt_succ N
  let H := homotopy hm R R.continuous
  have inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X := by
    intro s hs i
    rw [show piece H i s = _ from piece_eq hm R R.continuous i s]
    exact stays_in R R.continuous tube s (approxSimplex hm s)
      (hx s (Finsupp.mem_support_iff.mp hs)) (close s (Finsupp.mem_support_iff.mp hs))
      (spatial i) (temporal i)
  refine ⟨prism H j c, inside_prism H X c inside, ?_, ?_⟩
  · intro smooth
    apply (smooth_inside_prism H X c inside ?_).2
    intro s hs i
    rw [show piece H i s = _ from piece_eq hm R R.continuous i s]
    exact smooth_simplex R hR s (approxSimplex hm s) (smooth s (Finsupp.mem_support_iff.mp hs))
      (approxSimplex_smooth hm s) (spatial i) (temporal i)
  · exact (boundary_on_cycle H c hz).trans
      (congrArg₂ (fun u v : Chain j (HSpace n) => u - v)
        (endpoint_zero hm R fixed c hx) (endpoint_one hm R c))

theorem image_cycle {m : ℕ} (hm : 0 < m) (R : C(HSpace n,HSpace n))
    (c : Chain j (HSpace n)) (hz : IsCycle c) : IsCycle (image j hm R c) := by
  cases j with
  | zero => trivial
  | succ p =>
    change boundary p c = 0 at hz
    change boundary p (image (p+1) hm R c) = 0
    rw [image_boundary, hz, map_zero]

theorem bijective {d : ℕ} (hX : SmoothProj n d X) (j : ℕ) :
    Function.Bijective (comparison j X) := by
  obtain ⟨r, hr, fixed, δ, hδ, tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r, hr.continuous⟩
  constructor
  · apply injective_of_prism R hr hδ tube
    intro N c hx hs hz close
    obtain ⟨P, hp, smooth, boundary_eq⟩ := supported_prism N R hr fixed tube c hx hz close
    exact ⟨P, hp, smooth hs, boundary_eq⟩
  · apply comparison_surjective_of_representatives
    intro c hx hz
    obtain ⟨N, hN⟩ := eventually_close c hδ
    have close := hN N le_rfl
    obtain ⟨P, hp, _, boundary_eq⟩ := supported_prism N R hr fixed tube c hx hz close
    exact ⟨image j (Nat.zero_lt_succ N) R c, image_in_tube R tube c hx close,
      image_smooth _ R hr c, image_cycle _ R c hz, P, hp, boundary_eq⟩

noncomputable def equivalence {d : ℕ} (hX : SmoothProj n d X) (j : ℕ) :
    SmoothHomology j X ≃ₗ[ℚ] rationalHomology j X :=
  LinearEquiv.ofBijective (comparison j X) (bijective hX j)

theorem equivalence_apply {d : ℕ} (hX : SmoothProj n d X) (j : ℕ)
    (z : SmoothHomology j X) : equivalence hX j z = comparison j X z := rfl

end W863GlobalSmoothing
