module

public import FiniteSlopeTranslations

public section
open Filter Topology
namespace Erdos120Research

/-- At each prescribed slope, the same finite sample and open periodic arc
continue to work throughout a neighborhood, uniformly over all translations. -/
theorem finite_slopes_nearby_all_translations {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    (N : ℕ) (s : Fin N → ℝ) (hs : ∀ i, s i ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (g : Fin N × Fin M → ℕ), 0 < M ∧ Function.Injective g ∧
      ∀ T : ℝ, ∃ f : ℤ, 0 < f ∧ T < (f : ℝ) ∧ ∀ (i : Fin N),
        ∀ᶠ t in 𝓝 (s i), ∀ b : ℝ, ∃ (j : Fin M) (z : ℤ),
          (z : ℝ) < (f : ℝ) * (b + t * a (g (i,j))) ∧
          (f : ℝ) * (b + t * a (g (i,j))) < (z : ℝ) + ε := by
  obtain ⟨M, g, hM, hg, hinter⟩ :=
    finite_slopes_all_translations ha hzero N s hs (ε/2) (by linarith)
  refine ⟨M, g, hM, hg, ?_⟩
  intro T
  obtain ⟨f, hf, hT, hall⟩ := hinter T
  refine ⟨f, hf, hT, ?_⟩
  intro i
  let Δ (j : Fin M) (t : ℝ) := (f : ℝ) * (t - s i) * a (g (i,j))
  have hsmall (j : Fin M) : ∀ᶠ t in 𝓝 (s i), -ε/4 < Δ j t ∧ Δ j t < ε/4 := by
    have hc : Continuous (Δ j) := by unfold Δ; fun_prop
    have hzero' : Δ j (s i) = 0 := by simp [Δ]
    have hlim : Tendsto (Δ j) (𝓝 (s i)) (𝓝 0) := hzero' ▸ hc.tendsto (s i)
    exact (hlim.eventually_const_lt (by linarith : -ε/4 < 0)).and
      (hlim.eventually_lt_const (by linarith : 0 < ε/4))
  filter_upwards [eventually_all.mpr hsmall] with t ht
  intro b
  have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  obtain ⟨j, z, hz₁, hz₂⟩ := hall i (b - (ε/4)/f)
  have hshift : (f : ℝ) * (b + t * a (g (i,j))) =
      (f : ℝ) * (b - (ε/4)/f + s i * a (g (i,j))) + ε/4 + Δ j t := by
    unfold Δ
    field_simp [hfr]
    ring
  refine ⟨j, z, ?_⟩
  rw [hshift]
  exact ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩

/-- An open set of slopes contains the entire prescribed family. Each slope
in it inherits one of the finite sample blocks, good for every translation. -/
theorem open_set_of_blocked_slopes {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    (N : ℕ) (s : Fin N → ℝ) (hs : ∀ i, s i ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (g : Fin N × Fin M → ℕ), 0 < M ∧ Function.Injective g ∧
      ∀ T : ℝ, ∃ f : ℤ, 0 < f ∧ T < (f : ℝ) ∧
        ∃ U : Set ℝ, IsOpen U ∧ (∀ i, s i ∈ U) ∧
          ∀ t ∈ U, ∃ i : Fin N, ∀ b : ℝ, ∃ (j : Fin M) (z : ℤ),
            (z : ℝ) < (f : ℝ) * (b + t * a (g (i,j))) ∧
            (f : ℝ) * (b + t * a (g (i,j))) < (z : ℝ) + ε := by
  obtain ⟨M, g, hM, hg, hinter⟩ :=
    finite_slopes_nearby_all_translations ha hzero N s hs ε hε
  refine ⟨M, g, hM, hg, ?_⟩
  intro T
  obtain ⟨f, hf, hT, hall⟩ := hinter T
  let good (i : Fin N) : Set ℝ := {t | ∀ b : ℝ, ∃ (j : Fin M) (z : ℤ),
    (z : ℝ) < (f : ℝ) * (b + t * a (g (i,j))) ∧
    (f : ℝ) * (b + t * a (g (i,j))) < (z : ℝ) + ε}
  refine ⟨f, hf, hT, ⋃ i, interior (good i), isOpen_iUnion (fun _ => isOpen_interior), ?_, ?_⟩
  · intro i
    exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (hall i)⟩
  · intro t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact ⟨i, interior_subset hi⟩

end Erdos120Research

#print axioms Erdos120Research.open_set_of_blocked_slopes
#print axioms Erdos120Research.finite_slopes_nearby_all_translations
