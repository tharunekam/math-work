import W383Registered
import CenterGap

namespace Rule30RegisteredFrontier
open Rule30CenterGap (blackCount HalfFrequency)
open Rule30UniformRays (ray)

private theorem counted (n : Nat) :
    (∑ i ∈ Finset.range n, if Rule30.centerColumn i then (1:Int) else -1) =
      2*(blackCount Rule30.state n:Int)-(n:Int) := by
  induction n with
  | zero => simp [blackCount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    cases h : Rule30.state n 0 <;>
      simp [blackCount,Rule30.centerColumn,h] <;> omega

/-- The two natural-count inequalities express exactly the canonical signed discrepancy. -/
theorem registered_iff :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔ HalfFrequency Rule30.state := by
  unfold OMA.R_Rule30_centerColumn_frequency_half_R1.H2 HalfFrequency
  constructor
  · intro h q
    by_cases pos : 0<q
    · obtain ⟨N,hn⟩:=h q (by omega)
      refine ⟨N,?_⟩
      intro n hn'
      have z:=hn n hn'
      rw [counted] at z
      let d : Int:=2*(blackCount Rule30.state n:Int)-(n:Int)
      have low:=(mul_le_mul_of_nonneg_left (neg_le_abs d) (show (0:Int)≤(q:Int) by positivity)).trans z
      have high:=(mul_le_mul_of_nonneg_left (le_abs_self d) (show (0:Int)≤(q:Int) by positivity)).trans z
      dsimp [d] at low high
      constructor <;> zify <;> nlinarith
    · have zero:q=0:=by omega
      subst q
      exact ⟨0,fun n _=>by simp⟩
  · intro h q hq
    obtain ⟨N,hn⟩:=h q
    refine ⟨N,?_⟩
    intro n hn'
    rw [counted]
    obtain ⟨low,high⟩:=hn n hn'
    zify at low high
    by_cases sign : 0≤2*(blackCount Rule30.state n:Int)-(n:Int)
    · rw [abs_of_nonneg sign]
      nlinarith
    · rw [abs_of_neg (by omega)]
      nlinarith

/-- Exact necessary condition for the outstanding registered center-density step. -/
theorem necessary (h : OMA.R_Rule30_centerColumn_frequency_half_R1.H2) (k : Nat) :
    ∃N,∀r,N≤2^r →
      k*(ray Rule30.state (fun _=>rfl) (fun _ _=>rfl) r-2^r)≤2^r :=
  Rule30CenterGap.half_forces_frontier Rule30.state (fun _=>rfl) (fun _ _=>rfl)
    (registered_iff.1 h) k

end Rule30RegisteredFrontier
#print axioms Rule30RegisteredFrontier.registered_iff
#print axioms Rule30RegisteredFrontier.necessary
