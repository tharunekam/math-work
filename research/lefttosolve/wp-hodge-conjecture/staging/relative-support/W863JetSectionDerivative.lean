import W863JetGraph
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Staged analytic adapter, not native verified. The graph section's
actual complex Fréchet derivative recovers the singular-jet equations
on the standard coordinate vectors. -/
namespace W863JetGraph
open scoped BigOperators

noncomputable def graphSection {d m : ℕ}
    (f : (Fin d → ℂ) → Fin m → ℂ) (a : Coeff d m)
    (z : Fin d → ℂ) : ℂ :=
  a.1 + (∑ l, a.2.1 l * z l) + (∑ i, a.2.2 i * f z i)

noncomputable def graphSectionLinear {d m : ℕ}
    (A : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) (a : Coeff d m) :
    (Fin d → ℂ) →L[ℂ] ℂ :=
  (∑ l : Fin d, a.2.1 l • ContinuousLinearMap.proj l) +
    (∑ i : Fin m, a.2.2 i • A i)

/-- The actual derivative is the sum of the affine and nonpivot pieces. -/
theorem graphSection_hasFDerivAt {d m : ℕ}
    (f : (Fin d → ℂ) → Fin m → ℂ) (a : Coeff d m)
    (z : Fin d → ℂ) (A : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
    (hA : ∀ i, HasFDerivAt (fun w => f w i) (A i) z) :
    HasFDerivAt (graphSection f a) (graphSectionLinear A a) z := by
  have hp : HasFDerivAt
      (fun w : Fin d → ℂ => ∑ l : Fin d, a.2.1 l * w l)
      (∑ l : Fin d, a.2.1 l •
        (ContinuousLinearMap.proj l : (Fin d → ℂ) →L[ℂ] ℂ)) z := by
    apply HasFDerivAt.fun_sum
    intro l _
    exact ((ContinuousLinearMap.proj l : (Fin d → ℂ) →L[ℂ] ℂ).hasFDerivAt).const_mul _
  have hn : HasFDerivAt
      (fun w : Fin d → ℂ => ∑ i : Fin m, a.2.2 i * f w i)
      (∑ i : Fin m, a.2.2 i • A i) z := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (hA i).const_mul _
  exact (hp.const_add a.1).add hn

/-- The linear map in the derivative formula evaluates to the jet
derivative entry on each standard axis. -/
theorem graphSectionLinear_axis {d m : ℕ}
    (A : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) (a : Coeff d m)
    (l : Fin d) :
    graphSectionLinear A a (Pi.single l 1) =
      a.2.1 l + ∑ i, a.2.2 i * A i (Pi.single l 1) := by
  simp only [graphSectionLinear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

/-- A zero that avoids the singular jet has nonzero complex Fréchet
derivative. No converse involving a basis expansion is necessary. -/
theorem graphSection_regular_of_not_singularJet {d m : ℕ}
    (f : (Fin d → ℂ) → Fin m → ℂ) (a : Coeff d m)
    (z : Fin d → ℂ) (A : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
    (hA : ∀ i, HasFDerivAt (fun w => f w i) (A i) z)
    (h : ¬ SingularJet z (f z) (fun l i => A i (Pi.single l 1)) a)
    (hz : graphSection f a z = 0) :
    fderiv ℂ (graphSection f a) z ≠ 0 := by
  intro he
  apply h
  constructor
  · exact hz
  · intro l
    have hzero : graphSectionLinear A a = 0 :=
      (graphSection_hasFDerivAt f a z A hA).fderiv.symm.trans he
    have e := graphSectionLinear_axis A a l
    rw [hzero, ContinuousLinearMap.zero_apply] at e
    exact e.symm

end W863JetGraph
