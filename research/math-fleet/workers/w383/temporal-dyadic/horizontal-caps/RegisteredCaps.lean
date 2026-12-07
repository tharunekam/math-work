import W383Registered
import CapSeed

namespace Rule30RegisteredCaps
open Rule30CapCounts (total whiteValue)
open Rule30CapDepth (depth)
open Rule30CapBalance (distance)
open Rule30CapHalf (Half)

private theorem physical : Rule30BlackWitness.Law Rule30.state := fun _ _=>rfl
private theorem seeded : Rule30CapSeed.Seed Rule30.state := fun _=>rfl

private theorem signed (n : Nat) :
    (∑ i ∈ Finset.range n, if Rule30.centerColumn i then (1:Int) else -1)=
      (n:Int)-2*(total (fun t=>whiteValue (Rule30.state t 0)) n:Int) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    cases h:Rule30.state n 0 <;>
      simp [total,whiteValue,Rule30.centerColumn,h] <;> omega

theorem actual_balance (n : Nat) : total (depth Rule30.state) n=
    total (fun t=>whiteValue (Rule30.state t 0)) n+distance Rule30.state n :=
  Rule30CapBalance.prefix_balance Rule30.state physical
    (Rule30CapSeed.cone _ seeded physical) (Rule30CapSeed.anchor _ seeded physical) n

private theorem half_white : OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔
    Half (total (fun t=>whiteValue (Rule30.state t 0))) := by
  unfold OMA.R_Rule30_centerColumn_frequency_half_R1.H2 Half
  constructor
  · intro h k
    by_cases pos:0<k
    · obtain ⟨N,good⟩:=h k (by omega)
      refine ⟨N,?_⟩
      intro n hn
      have a:=good n hn
      rw [signed] at a
      let W:=total (fun t=>whiteValue (Rule30.state t 0)) n
      let d:=(n:Int)-2*(W:Int)
      have lo:=(mul_le_mul_of_nonneg_left (neg_le_abs d) (show (0:Int)≤(k:Int) by positivity)).trans a
      have hi:=(mul_le_mul_of_nonneg_left (le_abs_self d) (show (0:Int)≤(k:Int) by positivity)).trans a
      change k*n≤2*k*W+n ∧ 2*k*W≤k*n+n
      dsimp [d] at lo hi
      constructor <;> zify <;> nlinarith
    · have eq:k=0:=by omega
      subst k
      exact ⟨0,fun _ _=>by simp⟩
  · intro h k _
    obtain ⟨N,good⟩:=h k
    refine ⟨N,?_⟩
    intro n hn
    rw [signed]
    obtain ⟨lo,hi⟩:=good n hn
    zify at lo hi
    by_cases zero : 0≤(n:Int)-2*(total (fun t=>whiteValue (Rule30.state t 0)) n:Int)
    · rw [abs_of_nonneg zero]
      nlinarith
    · rw [abs_of_neg (by omega)]
      nlinarith

/-- An exact equivalent of the registered outstanding premise, involving only
averages of the horizontal black-run depths on the singleton's genuine rows. -/
theorem registered_iff_raw :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔ Half (total (depth Rule30.state)) :=
  half_white.trans (Rule30CapHalf.half_iff_raw Rule30.state physical
    (Rule30CapSeed.cone _ seeded physical) (Rule30CapSeed.anchor _ seeded physical))

end Rule30RegisteredCaps
#print axioms Rule30RegisteredCaps.actual_balance
#print axioms Rule30RegisteredCaps.registered_iff_raw
