import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# The physical-volume order in the canonical Wilson continuum limit

Every compactly supported separated test eventually fits in the physical
box along a strictly increasing order. Refining an accepted volume order
leaves both the fixed-volume mesh limits and the outer limit valid.
-/

namespace W9061591.WilsonContinuum

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

variable {g : GaugeGroup} (C : WilsonFamily g)

theorem eventually_suitable {order : ℕ → ℕ} (increasing : StrictMono order)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ k : ℕ in atTop, C.suitable (order k) t := by
  have hc : IsCompact (tsupport t) := t.hasCompactSupport
  obtain ⟨b,hb⟩ := hc.isBounded.subset_ball (0 : Points n)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*b)
  have index_le (k : ℕ) : k ≤ (C.period (order k)).val := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        ((C.periodStrict.comp increasing) (Nat.lt_succ_self k)))
  filter_upwards [eventually_ge_atTop j] with k hk
  intro x hx i a
  have hn : ‖x‖ < b := by simpa only [Metric.mem_ball,dist_zero_right] using hb hx
  have he : |x i a| ≤ ‖x‖ := by
    calc
      _ = ‖x i a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x i‖ := PiLp.norm_apply_le (x i) a
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hp : (j:ℝ) ≤ ((C.period (order k)).val : ℝ) := by exact_mod_cast hk.trans (index_le k)
  exact abs_lt.mp (lt_of_le_of_lt he (by linarith))

theorem converges_subsequence {order refine : ℕ → ℕ}
    {F : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (given : C.Converges order F) (strict : StrictMono refine) :
    C.Converges (order ∘ refine) F := by
  intro n v t
  obtain ⟨fits,row,inner,outer⟩ := given n v t
  exact ⟨strict.tendsto_atTop.eventually fits,row,inner,outer.comp strict.tendsto_atTop⟩

theorem converges_iff_rows {order : ℕ → ℕ} (strict : StrictMono order)
    (F : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    C.Converges order F ↔ ∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
      ∃ row : ℕ → ℂ,
        (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (order k)) atTop (𝓝 (∫ x, t x * F v x)) := by
  constructor
  · intro h n v t
    exact (h n v t).2
  · intro h n v t
    exact ⟨eventually_suitable C strict t, h n v t⟩

end W9061591.WilsonContinuum
