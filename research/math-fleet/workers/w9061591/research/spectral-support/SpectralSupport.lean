import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace MathFleet.YangMillsSpectral
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

def band (b : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < b}
def positive : Set Spacetime := {p | 0 < time p}

private theorem measurable_time : Measurable time := by
  unfold time
  fun_prop

theorem measurable_positive : MeasurableSet positive :=
  measurableSet_lt measurable_const measurable_time

theorem measurable_band (b : ℝ) : MeasurableSet (band b) :=
  measurable_positive.inter (measurableSet_lt measurable_time measurable_const)

theorem projection_zero_of_subset {A B : Set Spacetime}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : A ⊆ B)
    (hz : E.projection B = 0) : E.projection A = 0 := by
  have h := E.intersection hA hB
  rw [inter_eq_left.mpr hab, hz] at h
  simpa using h.symm

theorem nonzero_positive_iff_exists_band :
    E.projection positive ≠ 0 ↔ ∃ b : ℝ, 0 < b ∧ E.projection (band b) ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra hn
    let B : ℕ → Set Spacetime := fun n => band ((n : ℝ) + 1)
    have hm (n : ℕ) : MeasurableSet (B n) := measurable_band _
    have hz (n : ℕ) : E.projection (B n) = 0 := by
      by_contra hnon
      exact hn ⟨(n : ℝ) + 1, by positivity, hnon⟩
    have hu : (⋃ n, B n) = positive := by
      ext p
      constructor
      · intro hp
        obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        exact hn.1
      · intro hp
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact mem_iUnion.mpr ⟨n, hp, by linarith⟩
    have hd (n : ℕ) : E.projection (disjointed B n) = 0 :=
      projection_zero_of_subset E (MeasurableSet.disjointed hm n) (hm n)
        (disjointed_le B n) (hz n)
    apply h
    ext x
    have hs := E.countablyAdditive (disjointed B) (MeasurableSet.disjointed hm)
      (disjoint_disjointed B) x
    rw [iUnion_disjointed, hu] at hs
    simp only [hd, zero_apply] at hs
    exact hs.unique hasSum_zero
  · rintro ⟨b, _, h⟩ hz
    exact h (projection_zero_of_subset E (measurable_band b) measurable_positive
      (fun _ hp => hp.1) hz)

theorem positiveFiniteMassGap_iff {L : FieldLabels} (T : WightmanTheory H L) :
    PositiveFiniteMassGap T ↔
      (∃ gap : ℝ, 0 < gap ∧ T.energyMomentum.projection (band gap) = 0) ∧
      T.energyMomentum.projection positive ≠ 0 := by
  constructor
  · rintro ⟨g, b, hg, hb, hz, hn⟩
    exact ⟨⟨g, hg, hz⟩, (nonzero_positive_iff_exists_band T.energyMomentum).mpr ⟨b, hb, hn⟩⟩
  · rintro ⟨⟨g,hg,hz⟩, hp⟩
    obtain ⟨b,hb,hn⟩ := (nonzero_positive_iff_exists_band T.energyMomentum).mp hp
    exact ⟨g,b,hg,hb,hz,hn⟩

end MathFleet.YangMillsSpectral
