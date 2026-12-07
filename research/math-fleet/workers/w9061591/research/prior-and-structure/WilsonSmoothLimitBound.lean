import WilsonQuadratureL1
import WilsonContinuousKernelBound

namespace W9061591.WilsonKernel
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonQuadrature MeasureTheory Filter Set
open scoped Topology

theorem candidate_test_integrable {n : ℕ} {F : Points n → ℂ}
    (smooth : ContinuousOn F (WilsonFamily.separated n)) (t : WilsonFamily.SeparatedTest n) :
    Integrable (fun x => t x*F x) := by
  have c : Continuous (fun x => t x*F x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ WilsonFamily.separated n
    · exact (map_continuous t).continuousAt.mul ((smooth x h).continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds h))
    · have out : x ∉ tsupport t := fun hx => h (t.tsupport_subset hx)
      have ev := notMem_tsupport_iff_eventuallyEq.mp out
      apply (show ContinuousAt (fun _ : Points n => (0:ℂ)) x from continuousAt_const).congr
      filter_upwards [ev] with y hy
      change (0:ℂ) = t y*F y
      rw [show t y = 0 from hy,zero_mul]
  exact c.integrable_of_hasCompactSupport (TestFunctionClass.map_hasCompactSupport t).mul_right

theorem converges_dominated {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {F : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (cv : C.Converges order F)
    {n : ℕ} (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (bound : ∀ N p x, ‖C.finiteMoment N p v x‖ ≤ 1) :
    ‖∫ x, t x*F v x‖ ≤ ∫ x, ‖t x‖ := by
  obtain ⟨ok,row,inside,outside⟩ := cv n v t
  apply le_of_tendsto_of_tendsto outside.norm tendsto_const_nhds
  filter_upwards [ok] with k hk
  exact mesh_limit_L1_bound C _ v t (fun N => bound N _) (inside _ hk)

theorem smooth_Wilson_limit_bound {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {F : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (cv : C.Converges order F)
    {n : ℕ} (v : Fin n → C.Token) (smooth : ContinuousOn (F v) (WilsonFamily.separated n))
    (bound : ∀ N p x, ‖C.finiteMoment N p v x‖ ≤ 1)
    {x : Points n} (separated : x ∈ WilsonFamily.separated n) : ‖F v x‖ ≤ 1 :=
  continuous_separated_kernel_bound smooth (candidate_test_integrable smooth)
    (fun t => converges_dominated cv v t bound) separated

end W9061591.WilsonKernel
