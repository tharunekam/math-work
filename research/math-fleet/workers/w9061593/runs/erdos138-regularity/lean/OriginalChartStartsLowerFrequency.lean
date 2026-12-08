import OriginalWindowRestartsFrequency
import OriginalPackedEnergyConstants
import RegisteredScalarPhysicalSelector

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting
open scoped BigOperators

/-- A common-step model in m+2 genuinely marked frequency directions
produces actual original scalar frequency marks in m+1 directions on
every retained member of a single disjoint physical grid. The new
amplitude is normalized in its own prime modulus at arbitrary m. -/
theorem original_chart_starts_lower_frequency {p L p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (m : ℕ) (large : m+3 < p) (side : 0 < L)
    (oldFit : (m+3)*(2*L) ≤ p) (newFit : (m+3)*(2*L) ≤ p')
    (upper : p' ≤ 4*((m+3)*(2*L))) (c : Finset (Fin (m+2)) → ZMod p)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (χ : AddChar (ZMod p) ℂ)
    (b : Fin (m+2) → ZMod p) (q : ZMod p) (nonzero : q ≠ 0) {β : ℝ}
    (pos : 0 < β) (signal : β ≤ 𝔼 j : Fin (m+2) → Fin L,
      let h (i : Fin (m+2)) := b i + q*((j i).val : ZMod p)
      Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    let K := (m+3)*(2*L)
    let α := ((1/(4*((m+3 : ℕ) : ℝ)))^(2*(m+3))*(β/(4:ℝ)^(m+2))/4)^(2^(m+3) : ℕ)
    ∃ (P : Finset (Option (Fin (m+2))) → (ZMod p)[X]) (v : Fin (m+3) → Bool) (a : ZMod p)
        (J : Finset (Fin (p/K))),
      (∀ U, (P U).natDegree ≤ m+3) ∧
      (β/(4:ℝ)^(m+2))*(p:ℝ) ≤ 4*(2:ℝ)^(m+3)*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun (z : Fin (p/K) × Fin K) => a+q*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
      ∀ j ∈ J, ∃ π : ℂ → ℝ, (π = Complex.re ∨ π = Complex.im) ∧
        let t := a+q*((j.val*K : ℕ) : ZMod p)
        let g := fun z : ZMod p' => π (windowExtension K (originalWindowSignal P f χ q t b v) z)
        ∃ (ξ : (Fin (m+1) → ZMod p') → ZMod p') (A : Finset (Fin (m+1) → ZMod p')),
          α/2*(Fintype.card (Fin (m+1) → ZMod p') : ℝ) ≤ A.card ∧
          ∀ h ∈ A, α/2 ≤ Complex.normSq (𝔼 x : ZMod p',
            frequencyIntegrand g (ξ h) ZMod.stdAddChar h x) := by
  dsimp only
  obtain ⟨P, v, a, J, degree, area, disjoint, windows⟩ :=
    original_packed_real_energy (d := m+1) large side oldFit newFit c f hf χ b q nonzero pos signal
  refine ⟨P, v, a, J, degree, area, disjoint, ?_⟩
  intro j hj
  obtain ⟨π, component, energy⟩ := windows j hj
  refine ⟨π, component, ?_⟩
  let K := (m+3)*(2*L)
  let t := a+q*((j.val*K : ℕ) : ZMod p)
  let G : ZMod p' → ℂ := windowExtension K (originalWindowSignal P f χ q t b v)
  have bounded (z : ZMod p') : |π (G z)| ≤ 1 := by
    have cap : ‖G z‖ ≤ 1 := genuine_window_bound (original_window_unit P f hf χ q t b v) z
    rcases component with rfl | rfl
    · exact (Complex.abs_re_le_norm _).trans cap
    · exact (Complex.abs_im_le_norm _).trans cap
  have genuine := packed_real_energy_uniform (d := m+1) (W := 2*L) (by omega)
    upper (Fact.out : p'.Prime).pos pos.le energy
  obtain ⟨ξ, A, mass, heavy⟩ :=
    ordinary_window_restarts_frequency m (fun z => π (G z)) bounded (by positivity) genuine
  refine ⟨fun h => AddChar.zmodAddEquiv.symm (ξ h), A, mass, ?_⟩
  intro h hh
  rw [← OMA.FiniteFourierCubes.Registered.character_eq_physical_integrand]
  exact heavy h hh

end E138Regularity.Higher
