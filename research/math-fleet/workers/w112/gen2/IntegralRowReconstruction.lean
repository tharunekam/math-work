import Mathlib

/-! Integral row reconstruction for consecutive matrices in an exact chain complex. -/
namespace W112.IntegralRowReconstruction

variable {R C H O : Type*}

theorem scalar_mulVec [Fintype C] (A : Matrix R C ℤ) (d : ℤ) (v : C → ℤ) :
    A.mulVec (fun j => d * v j) = fun i => d * A.mulVec v i := by
  classical
  funext i
  change (∑ j : C, A i j * (d * v j)) = d * ∑ j : C, A i j * v j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cancellation in the torsion-free target makes the image of the next boundary saturated. -/
theorem saturated_image [Fintype C] [Fintype H] (A : Matrix R C ℤ) (D : Matrix C H ℤ)
    (exactness : ∀ v : C → ℤ, A.mulVec v = 0 ↔ ∃ z, D.mulVec z = v)
    (v : C → ℤ) {d : ℤ} (nonzero : d ≠ 0) (z : H → ℤ)
    (multiple : D.mulVec z = fun j => d * v j) :
    ∃ w, D.mulVec w = v := by
  apply (exactness v).mp
  have killed := (exactness (fun j => d * v j)).mpr ⟨z,multiple⟩
  rw [scalar_mulVec] at killed
  funext i
  have coordinate := congrFun killed i
  change d * A.mulVec v i = 0 at coordinate
  exact (mul_eq_zero.mp coordinate).resolve_left nonzero

/-- If chosen coordinate rows generate the integral row lattice and are independent over
the rationals, every integral prescription on those coordinates extends through D. -/
theorem prescribe [Fintype C] [Fintype H] [Fintype O]
    (A : Matrix R C ℤ) (D : Matrix C H ℤ) (row : O → C) (E : Matrix C O ℤ)
    (exactness : ∀ v : C → ℤ, A.mulVec v = 0 ↔ ∃ z, D.mulVec z = v)
    (section_on : ∀ f : O → ℤ, ∀ i, E.mulVec f (row i) = f i)
    (reconstruct : ∀ z : H → ℤ, E.mulVec (fun i => D.mulVec z (row i)) = D.mulVec z)
    (independent : ∀ f : O → ℤ, ∃ d : ℤ, d ≠ 0 ∧ ∃ z : H → ℤ,
      ∀ i, D.mulVec z (row i) = d * f i) (f : O → ℤ) :
    ∃ w : H → ℤ, ∀ i, D.mulVec w (row i) = f i := by
  obtain ⟨d,hd,z,hz⟩ := independent f
  have scaled : D.mulVec z = fun j => d * E.mulVec f j := by
    calc
      _ = E.mulVec (fun i => D.mulVec z (row i)) := (reconstruct z).symm
      _ = E.mulVec (fun i => d * f i) := congrArg E.mulVec (funext hz)
      _ = _ := scalar_mulVec E d f
  obtain ⟨w,hw⟩ := saturated_image A D exactness (E.mulVec f) hd z scaled
  exact ⟨w,fun i => (congrFun hw (row i)).trans (section_on f i)⟩

end W112.IntegralRowReconstruction
