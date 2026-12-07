import WilsonHaar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

open Filter Function Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Topology ContDiff

namespace WilsonTranslationWindows

/-- Every separated marked configuration admits a compact smooth cutoff for the Ward identity. -/
theorem exists_window {n : ℕ} (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1)) :
    ∃ χ : Spacetime → ℝ, TranslationWindow x χ := by
  classical
  have hinj : Injective x.ofLp := hx
  let spectators : Set Spacetime := Set.range (fun i : Fin n => x i.succ)
  have hclear : x 0 ∈ spectatorsᶜ := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i (hinj hi)
  have hop : IsOpen spectatorsᶜ := (Set.finite_range (fun i : Fin n => x i.succ)).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hclear)
  let b : ContDiffBump (x 0) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.eventuallyEq_one, ?_⟩
  intro i hi
  rw [b.tsupport_eq] at hi
  have hdist : dist (x i.succ) (x 0) ≤ r / 2 := hi
  have hnear : x i.succ ∈ Metric.ball (x 0) r := (Metric.mem_ball).mpr (by linarith)
  exact hball hnear ⟨i, rfl⟩

end WilsonTranslationWindows
