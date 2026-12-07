import WilsonQuantizedAction

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory Set

theorem haar_action_small_ball (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (M : ℕ) (hm : 0 < M) :
    1/(((2*M+1)^(2*(g.n+1)^2) : ℕ) : ℝ) ≤
      haar.real {u : g.image | action u ≤ 4*((g.n+1 : ℕ):ℝ)/(M:ℝ)} := by
  classical
  let T : Set g.image := {u | action u ≤ 4*((g.n+1 : ℕ):ℝ)/(M:ℝ)}
  have measT : MeasurableSet T := measurableSet_le (action_continuous g).measurable measurable_const
  obtain ⟨c,hc⟩ := heavy_cell haar (code (g := g) M)
  let B : Set g.image := code M ⁻¹' {c}
  have positive : 0 < haar.real B := lt_of_lt_of_le (by positivity) hc
  obtain ⟨a,ha⟩ := nonempty_of_measureReal_ne_zero positive.ne'
  have inc : B ⊆ (fun x : g.image => a⁻¹*x) ⁻¹' T := by
    intro b hb
    change code M a = c at ha
    change code M b = c at hb
    change action (a⁻¹*b) ≤ _
    simpa [mul_assoc] using common_cell_action hm a⁻¹ b a a⁻¹ (hb.trans ha.symm) rfl
  have hmap := measurePreserving_mul_left haar a⁻¹
  calc
    _ = 1/(Fintype.card (Code g M):ℝ) := by rw [code_card]
    _ ≤ haar.real B := hc
    _ ≤ haar.real ((fun x : g.image => a⁻¹*x) ⁻¹' T) := measureReal_mono inc
    _ = (Measure.map (fun x : g.image => a⁻¹*x) haar).real T :=
      (map_measureReal_apply hmap.measurable measT).symm
    _ = _ := by rw [hmap.map_eq]

end W9061591.WilsonQuantization
