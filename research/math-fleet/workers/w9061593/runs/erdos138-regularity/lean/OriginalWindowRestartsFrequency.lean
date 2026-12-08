import DirectFourierSeed
import OriginalPackedRealEnergy
import OrdinaryEnergyToTerminalCubic

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting
open scoped BigOperators

/-- For every degree at least three, the actual reflected real cube has
nonnegative mass and so its complex norm is the real Boolean cube itself. -/
theorem real_cube_norm_is_mass {K:Type*} [Field K] [Fintype K] (n:ℕ) (f:K→ℝ) :
    ‖𝔼 x:K,𝔼 h:Fin (n+3)→K,physicalCubeProduct (fun (_:Fin (n+3)→Bool) z=>(f z:ℂ)) x h‖=
      𝔼 x:K,𝔼 h:Fin (n+3)→K,∏ w:Fin (n+3)→Bool,f (x+∑i,if w i then h i else 0) := by
  have positive (g:K→ℝ):0≤cubicEnergy g:=by
    unfold cubicEnergy cubeSquare;exact expect_nonneg (fun _ _=>sq_nonneg _)
  rw [real_physical_mean,Complex.norm_real,Real.norm_eq_abs]
  apply abs_of_nonneg
  rw [cube_as_cubic]
  exact expect_nonneg (fun t _=>positive _)

/-- An actual high-energy real window supplies an original Fourier
selector on a positive fraction of its direction tuples. -/
theorem ordinary_window_restarts_frequency {p:ℕ} [Fact p.Prime] (n:ℕ) (g:ZMod p→ℝ)
    (bounded:∀ x,|g x|≤1) {α:ℝ} (positive:0≤α)
    (h:α≤‖𝔼 x:ZMod p,𝔼 d:Fin (n+3)→ZMod p,
      physicalCubeProduct (fun (_:Fin (n+3)→Bool) z=>(g z:ℂ)) x d‖) :
    ∃ (ξ:(Fin (n+1)→ZMod p)→AddChar (ZMod p) ℂ) (A:Finset (Fin (n+1)→ZMod p)),
      α/2*(Fintype.card (Fin (n+1)→ZMod p):ℝ)≤A.card ∧
      ∀ t∈A,α/2≤Complex.normSq (fourierCoeff (fun x=>(multiDerivative g t x:ℂ)) (ξ t)) := by
  rw [real_cube_norm_is_mass] at h
  exact cube_direct_frequency_seed n g bounded positive h

end E138Regularity.Higher
