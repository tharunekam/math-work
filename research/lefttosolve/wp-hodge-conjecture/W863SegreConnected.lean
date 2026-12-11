import W863FlagGeometry
import W863SegreProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Path connectedness of the full projective factors and of their registered Segre image. -/

namespace W863SegreConnected

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry
open W863SegreCalculus W863SegreProduct Set

/-- Every point of the registered projective space is the normalized projector of a nonzero vector. -/
theorem full_eq_projector_image (n : ℕ) :
    Full n = projPt '' ({0}ᶜ : Set (Coordinates n)) := by
  ext x
  constructor
  · rintro ⟨z, _, hz, eq⟩
    exact ⟨z, hz, eq⟩
  · rintro ⟨z, hz, eq⟩
    exact ⟨z, by trivial, hz, eq⟩

/-- Even in complex dimension zero, the punctured source has real dimension at least two. -/
theorem isPathConnected_full (n : ℕ) : IsPathConnected (Full n) := by
  have dim : 1 < Module.finrank ℝ (Coordinates n) := by
    change 1 < Module.finrank ℝ (Fin (n+1) → ℂ)
    have hdim : Module.finrank ℝ (Fin (n+1) → ℂ) = (n+1) * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, smul_eq_mul]
    rw [hdim]
    omega
  have connected := isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank dim) (0 : Coordinates n)
  rw [full_eq_projector_image]
  exact connected.image' (fun z hz =>
    (W863ProjectorFamily.continuousAt_projector (show z ≠ 0 from hz)).continuousWithinAt)

/-- The continuous tensor map carries products of path-connected sets onto their Segre image. -/
theorem isPathConnected_image {n m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
    (hx : IsPathConnected X) (hy : IsPathConnected Y) : IsPathConnected (W863SegreProduct.image X Y) := by
  let tensor := fun p : HSpace n × HSpace m => matrixTensor p.1 p.2
  have eq : tensor '' (X ×ˢ Y) = W863SegreProduct.image X Y := by
    ext M
    constructor
    · rintro ⟨⟨x,y⟩, ⟨hX,hY⟩, he⟩
      exact ⟨x,hX,y,hY,he⟩
    · rintro ⟨x,hX,y,hY,he⟩
      exact ⟨(x,y), ⟨hX,hY⟩, he⟩
  rw [← eq]
  exact (hx.prod hy).image continuous_matrixTensor

theorem isPathConnected_variety (n m : ℕ) :
    IsPathConnected (W863SegreProduct.image (Full n) (Full m)) :=
  isPathConnected_image (isPathConnected_full n) (isPathConnected_full m)

theorem isConnected_variety (n m : ℕ) :
    IsConnected (W863SegreProduct.image (Full n) (Full m)) :=
  (isPathConnected_variety n m).isConnected

end W863SegreConnected
