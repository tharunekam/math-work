import W863JetAvoidance
import W863HolomorphicDerivative
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Staged alternate jet-regularity input. Holomorphicity on an open finite
complex product suffices; no separate AnalyticAt proof is required. -/
namespace W863JetGraph

theorem holomorphic_graph_jet_data {d m : ℕ}
    (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → Fin m → ℂ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℝ f U ∧
    (∀ z ∈ U, ∀ i, HasFDerivAt (fun x => f x i)
      (fderiv ℂ (fun x => f x i) z) z) ∧
    (∀ l i, DifferentiableOn ℝ
      (fun z => fderiv ℂ (fun x => f x i) z (Pi.single l 1)) U) := by
  have hcoord (i : Fin m) : DifferentiableOn ℂ (fun x => f x i) U :=
    differentiableOn_pi.mp hf i
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ((hf.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).differentiableWithinAt
  · intro z hz i
    exact ((hcoord i).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  · intro l i z hz
    have hd := W863HolomorphicDerivative.coordinate hU (hcoord i) l
    exact ((hd.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).differentiableWithinAt

/-- Same nonzero generic coefficient as the analytic variant, directly
from complex differentiability on the open graph domains. -/
theorem exists_nonzero_holomorphic_jet_avoider {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (hf : ∀ a, DifferentiableOn ℂ (f a) (U a))
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y)
    (hzero : ∀ a, toLocal a 0 = 0)
    (hchart : ∃ a z, z ∈ U a) :
    ∃ y : Coeff d m, y ≠ 0 ∧ ∀ a z, z ∈ U a →
      ¬ SingularJet z (f a z)
        (fun l i => fderiv ℂ (fun x => f a x i) z (Pi.single l 1))
        (toLocal a y) := by
  have hd := fun a => holomorphic_graph_jet_data (U a) (f a) (hU a) (hf a)
  obtain ⟨y, hy⟩ := exists_global_nonsingular_jet_w863 U f
    (fun a z l i => fderiv ℂ (fun x => f a x i) z (Pi.single l 1))
    toGlobal toLocal hU (fun a => (hd a).1) (fun a => (hd a).2.2)
    hGlobal hInv
  refine ⟨y, ?_, hy⟩
  intro he
  obtain ⟨a, z, hz⟩ := hchart
  apply hy a z hz
  rw [he, hzero a]
  simp [SingularJet]

end W863JetGraph
