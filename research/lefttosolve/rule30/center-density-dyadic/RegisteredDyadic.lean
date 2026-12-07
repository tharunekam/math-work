import W383Registered
import DyadicBlocks

/-! The registered center-density discrepancy is equivalent to cancellation on dyadic nonlinear blocks. -/

namespace Rule30DyadicAnd

private theorem actual_sum (n : Nat) :
    sum (fun i=>sign (Rule30.state i 0)) n =
      ∑ i ∈ Finset.range n, if Rule30.centerColumn i then (1:Int) else -1 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change sum (fun i=>sign (Rule30.state i 0)) n+sign (Rule30.state n 0)=_
    rw [ih]
    cases h : Rule30.state n 0 <;> simp [Rule30.centerColumn,h,sign]

/-- The exact registered unresolved discrepancy step is equivalent to
uniform signed cancellation of the explicit dyadic motif blocks. -/
theorem registered_H2_iff :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔
      SmallBlocks (blockValue Rule30.state) := by
  rw [←small_iff_motif_blocks Rule30.state (fun _=>rfl) (fun _ _=>rfl)]
  unfold OMA.R_Rule30_centerColumn_frequency_half_R1.H2 Small
  constructor
  · intro h q hq
    obtain ⟨n₀,hn⟩:=h q (by omega)
    exact ⟨n₀,fun n qn=>by rw [actual_sum]; exact hn n qn⟩
  · intro h q hq
    obtain ⟨n₀,hn⟩:=h q (by omega)
    exact ⟨n₀,fun n qn=>by rw [←actual_sum]; exact hn n qn⟩

end Rule30DyadicAnd
#print axioms Rule30DyadicAnd.registered_H2_iff
