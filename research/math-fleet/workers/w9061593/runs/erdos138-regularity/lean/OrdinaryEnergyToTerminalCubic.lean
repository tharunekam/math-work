import HigherDerivative
import OriginalRealPhysicalMean
import PolynomialMassQuadraticWindows

namespace E138Regularity.Higher
open Finset Complex OMA.AP4Counting
open scoped BigOperators ComplexConjugate

/-- Exact compatibility with the normalized energy of the upstream
prime-cyclic cubic inverse, including its nonnegative sign. -/
theorem original_cubic_energy_exact {K:Type*} [Field K] [Fintype K] (f:K→ℝ) :
    ‖𝔼 x:K,𝔼 h:Fin 3→K,physicalCubeProduct (fun (_:Fin 3→Bool) z=>(f z:ℂ)) x h‖=
      cubicEnergy f := by
  have zero (t:Fin 0→K):multiDerivative f t=f:=by funext x;simp [multiDerivative]
  have quantity :(𝔼 x:K,𝔼 h:Fin 3→K,∏ w:Fin 3→Bool,f (x+∑i,if w i then h i else 0))=
      cubicEnergy f:=by simpa only [zero,Fintype.expect_const] using cube_as_cubic 0 f
  have pos:0≤cubicEnergy f:=by unfold cubicEnergy cubeSquare;exact expect_nonneg (fun _ _=>sq_nonneg _)
  rw [real_physical_mean,quantity,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]

/-- The true terminal real window from physical descent satisfies the
stock normalized cubic inverse and yields actual quadratic-phase windows
of polynomial aggregate correlation. -/
theorem quadratic_windows_of_ordinary_energy {p:ℕ} [Fact p.Prime] (f:ZMod p→ℝ)
    (hf:∀ x,|f x|≤1) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (size:(2:ℝ)^220*Real.log (3/δ)^12≤Real.log (p:ℝ))
    (energy:δ^8≤‖𝔼 x:ZMod p,𝔼 h:Fin 3→ZMod p,
      physicalCubeProduct (fun (_:Fin 3→Bool) z=>(f z:ℂ)) x h‖) :
    ∃ (N:ℕ) (q:ZMod p) (θ φ:ZMod p→ℝ),q≠0 ∧
      Real.exp (Real.log (p:ℝ)/((2:ℝ)^104*Real.log (3/δ)^5))≤(N:ℝ) ∧ N≤p ∧
      (p:ℝ)*(N:ℝ)*((δ^8/2)*(δ/2)^10000/2)≤
        ∑ a:ZMod p,‖∑ j∈range N,(f (a+j•q):ℂ)*quadraticPhase (θ a) (φ a) j‖ := by
  rw [original_cubic_energy_exact] at energy
  exact polynomial_mass_quadratic_windows f hf δ hδ hδ1 size energy

end E138Regularity.Higher
