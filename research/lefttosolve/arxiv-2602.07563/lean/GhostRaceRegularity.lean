import GhostActualWinner

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostRaceRegularity
open WastlundGhostPhysicalLaw WastlundGhostStatistic WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

theorem positive (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      (∀ c,0 < (v c).1) ∧ ∀ r c,0 < (v c).2 r := by
  classical
  let rates (e : Option R × C) := e.1.elim a (fun _ => (1:ℝ))
  have hr (e : Option R × C) : 0 < rates e := by
    rcases e with ⟨o,c⟩
    cases o <;> simp [rates,ha]
  letI (e : Option R × C) : IsProbabilityMeasure (expMeasure (rates e)) := isProbabilityMeasure_expMeasure (hr e)
  let μ := Measure.pi (fun e => expMeasure (rates e))
  let A := {x : (Option R × C) → ℝ | ∀ e, 0 < x e}
  have hA : MeasurableSet A := by
    dsimp [A]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  have hm : μ A=1 := by simpa [μ,A] using WastlundExponentialRace.survive rates hr (le_refl (0:ℝ))
  have h : ∀ᵐ x ∂μ, x ∈ A := by
    rw [ae_iff]
    change μ Aᶜ=0
    rw [measure_compl hA (measure_ne_top _ _),hm,measure_univ,tsub_self]
  filter_upwards [(flattenLaw (R:=R) (C:=C) a ha).quasiMeasurePreserving.ae h] with v hv
  exact ⟨fun c => hv (none,c),fun r c => hv (some r,c)⟩

theorem differentClocks (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ c r, (v c).1 ≠ (v c).2 r := by
  classical
  filter_upwards [actualDistinct (R:=R) (C:=C) a ha] with v hv
  intro c r eq
  have e : (∑ j ∈ ({(none,c)} : Finset (Option R × C)),flatten v j)=
      ∑ j ∈ ({(some r,c)} : Finset (Option R × C)),flatten v j := by
    simpa only [Finset.sum_singleton,flatten,Option.elim_none,Option.elim_some] using eq
  have hs := hv _ _ e
  have e' : ((none,c) : Option R × C)=(some r,c) := Finset.singleton_inj.mp hs
  cases e'

/-- Simultaneous positivity, pairwise physical distinctness, and existence of
a unique winner for every nonempty permitted family on the actual clock law. -/
theorem regular (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      (∀ c,0 ≤ (v c).1) ∧ (∀ r c,0 ≤ (v c).2 r) ∧ (∀ c r,(v c).1 ≠ (v c).2 r) ∧
      ∀ F : Set (Finset (Edge R C)),F.Nonempty →
        ∃ s,uniqueBest F (fun r j => (v j).2 r) (fun j => (v j).1) s := by
  filter_upwards [positive (R:=R) (C:=C) a ha,differentClocks (R:=R) (C:=C) a ha,
    WastlundGhostActualWinner.simultaneous (R:=R) (C:=C) a ha] with v hv hne hu
  exact ⟨fun c => (hv.1 c).le,fun r c => (hv.2 r c).le,hne,hu⟩

end WastlundGhostRaceRegularity
