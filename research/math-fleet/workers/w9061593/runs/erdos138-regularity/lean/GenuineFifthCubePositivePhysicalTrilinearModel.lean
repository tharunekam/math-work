import GenuineFifthCubeTwoTrueHeightSlices
import TrilinearOnTrueSpatialBox

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- A genuine bounded real U5 signal supplies a single trilinear
frequency polynomial on a positive fraction of an arbitrarily large
three-dimensional physical box of common stride. Every retained
frequency has the original Fourier lower bound for the true cube
integrand. The density is uniform and the required prime is polynomial
in the requested side, at each fixed input signal level. -/
theorem genuine_fifth_cube_positive_physical_trilinear_model (α : ℝ) (ap : 0<α) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ m : Fin 8 → ZMod p, Nonempty (OriginalPhysicalSpatialBox p B
        {v | α/2≤Complex.normSq (𝔼 x : ZMod p,
          frequencyIntegrand f (originalSpatialTrilinear m v) ZMod.stdAddChar
            (Fin.cons (v 2) (originalSpatialPlane v)) x)} ε) := by
  classical
  obtain ⟨δ,γ,r₀,dp,gp,_,C₀,E₀,L,_,_,lp,seed⟩ := genuine_fifth_cube_two_true_height_slices α ap
  let d := min (((δ*γ)^3)/196608) 1
  have pos : 0<d := lt_min (by positivity) (by norm_num)
  obtain ⟨ε,ep,eu,C₁,E₁,refineBox⟩ := three_positive_original_spatial_planes d pos (min_le_right _ _)
  let J (B : ℕ) := max L (C₁*(B+1)^E₁)
  have wide : HasNaturalPolynomialBound J := (natural_polynomial_bound_const L).max
    ((natural_polynomial_bound_const C₁).mul ((natural_polynomial_bound_id.add (natural_polynomial_bound_const 1)).pow E₁))
  have size : HasNaturalPolynomialBound (fun B => C₀*(J B+1)^E₀) :=
    (natural_polynomial_bound_const C₀).mul ((wide.add (natural_polynomial_bound_const 1)).pow E₀)
  obtain ⟨C,E,host⟩ := size
  refine ⟨ε,ep,eu,C+1,E+1,by omega,by omega,?_⟩
  intro B p hp large f bound high
  letI : Fact p.Prime := hp
  have enlarge : C*(B+1)^E≤(C+1)*(B+1)^(E+1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega : 1≤B+1) (by omega))
  have jp : 0<J B := lp.trans_le (le_max_left _ _)
  obtain ⟨D,g,c,v,r,_,_,heavy,hor,ver,Γ,⟨box⟩⟩ := seed (J B) p (le_max_left _ _)
    (((host B).trans enlarge).trans large) f bound high
  let F := fun w z (_ : Unit) => g (Fin.cons z w)
  let s := box.box.baseHeight+box.first.val • Γ.step
  let t := box.box.baseHeight+box.second.val • Γ.step
  let R₀ := originalPairedSliceRequest (D : Set _) F c.origin s t hor
  let R₁ := originalYZFaceRequest (D : Set _) F c.origin hor ver
  let R₂ := originalZXFaceRequest (D : Set _) F c.origin hor ver
  let A := originalMixedTripleSupport box
  obtain ⟨spatial⟩ := original_mixed_support_spatial_box box jp
  let C' := spatial.weakenDensity (show d≤((δ*γ)^3/196608) from min_le_left _ _)
  have actual (w) (hw : w ∈ A) : originalSpatialPlane w ∈ R₀.domain ∧
      originalSpatialPlane (originalSpatialCycle w) ∈ R₁.domain ∧
      originalSpatialPlane (originalSpatialUncycle w) ∈ R₂.domain := by
    obtain ⟨_,h₀,h₁,h₂,_⟩ := original_three_residual_functions_on_support box hor ver w hw
    exact ⟨h₀,h₁,h₂⟩
  obtain ⟨m₀,m₁,m₂,⟨refined⟩⟩ := refineBox B (J B) p A C' ((le_max_right _ _).trans C'.width)
    (Bool × Unit) Unit Unit R₀ R₁ R₂ actual
  obtain ⟨m,⟨tri⟩⟩ := trilinear_on_true_spatial_box box hor ver m₀ m₁ m₂ refined
  refine ⟨fun k => m k (),⟨tri.enlargeDomain ?_⟩⟩
  intro u hu
  obtain ⟨site,agrees⟩ := hu
  have law := heavy _ _ site
  have same := agrees ()
  change g (Fin.cons (u 2) (originalSpatialPlane u))=originalSpatialTrilinear (fun k => m k ()) u at same
  rwa [same] at law

end E138Regularity.PhysicalProbeSampling
