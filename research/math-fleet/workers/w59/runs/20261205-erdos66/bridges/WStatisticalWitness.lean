import TernaryWitness
import TernaryTail

/-! Statistical convergence of the registered logarithmic quotient in terms of
the natural density of every metric deviation set. -/

open AdditiveCombinatorics Finset Filter
open scoped Classical Topology

namespace Erdos66Certificates.BaseFour

noncomputable def deviationCount (ε : ℝ) (N : ℕ) : ℕ :=
  ((range N).filter fun n =>
    ε ≤ dist ((sumRep S n : ℝ) / Real.log n) (2 / Real.log 4)).card

theorem statistical_convergence (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (deviationCount ε N : ℝ)/N) atTop (𝓝 0) := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp staircase_limit) ε hε)
  have hdev (N : ℕ) : deviationCount ε N ≤ K+exceptionalCount N := by
    let bad := (range N).filter fun n => sumRep S n ≠ 2*(Nat.log 4 n+1)
    have hsub : ((range N).filter fun n =>
        ε ≤ dist ((sumRep S n : ℝ)/Real.log n) (2/Real.log 4)) ⊆ range K ∪ bad := by
      intro n hn
      obtain ⟨hlt,hfar⟩ := Finset.mem_filter.mp hn
      by_cases h : n<K
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hlt,?_⟩
        intro he
        have hclose := hK n (Nat.le_of_not_gt h)
        have hnum : (sumRep S n : ℝ) = 2*(Nat.log 4 n : ℝ)+2 := by
          rw [he]
          push_cast
          ring
        rw [hnum] at hfar
        exact (not_lt_of_ge hfar) hclose
    exact (Finset.card_le_card hsub).trans (by simpa only [Finset.card_range] using
      Finset.card_union_le (range K) bad)
  have hk : Tendsto (fun N : ℕ => (K:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ => (K:ℝ)/N+(exceptionalCount N:ℝ)/N) atTop (𝓝 0) := by
    simpa only [add_zero] using hk.add exceptional_density_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
  · exact Eventually.of_forall fun _ => by positivity
  · apply Eventually.of_forall
    intro N
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hdev N

theorem nonzero_slope : (2:ℝ)/Real.log 4 ≠ 0 := by positivity

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.statistical_convergence
#print axioms Erdos66Certificates.BaseFour.nonzero_slope
