prelude
import WitegRealized5849
import WitegPending5849

namespace WitegUpper5849
open WitegForest WitegTagCancellation WitegRefinedPrices WitegRecordedMass WitegRecordedBlock
open WitegGenuineDispatch WitegRow5849 WitegPrimePoolCover WitegRealized5849

/-- The remaining analytical statement for a true multiplier and the
terminal members of an actual pending list, at the effective cutoff. -/
def LevelBudget (c : Config) (z m d : Nat) (stripped : Nat → Nat) : Prop :=
  ∀ (s : State) (ps : List Nat), Live c z m d stripped s ps →
    ∀ l ∈ WitegPruneRow5849.levels, 2^l.exponent = effective s →
    endpoints stripped ps * mkRat m d ≤ rawValue l.price

private theorem combine {r mass repeated floor endpoint price : Rat}
    (hr : 0 ≤ r) (hm : 0 ≤ repeated) (hf : 0 ≤ floor)
    (charge : mass ≤ floor*endpoint) (budget : endpoint*repeated ≤ price) :
    r*mass*repeated ≤ r*(price*floor) := by
  calc
    _ ≤ (r*(floor*endpoint))*repeated := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left charge hr) hm
    _ = (r*floor)*(endpoint*repeated) := by simp only [Rat.mul_assoc]
    _ ≤ (r*floor)*price := Rat.mul_le_mul_of_nonneg_left budget (Rat.mul_nonneg hr hf)
    _ = _ := by rw [Rat.mul_assoc,Rat.mul_comm floor price]

/-- A checked upper comparison contradicts the genuine state's conserved
balance whenever the recorded level price covers its terminal endpoints
and repeated multiplier. -/
theorem upper {c : Config} {z m d : Nat} {stripped : Nat → Nat}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d<m)
    (budget : LevelBudget c z m d stripped) (s : State) (flag : upperFlag s = true) :
    ¬ Realized c z m d stripped s := by
  rintro ⟨ps,live⟩
  obtain ⟨l,hl,b,_,es,eff,keys,cert,lt⟩ := upperFlag_sound flag
  obtain ⟨floorPos,pendingBound⟩ := pending_at base largeZ strict live keys cert
  have bounded := combine (nonnegative s.ratio.num s.ratio.den) (nonnegative m d)
    floorPos pendingBound (budget s ps live l hl eff)
  have balance := exact_balance live.balance (fun q h => live.sizes q (List.mem_append_right _ h))
  change Fraction.value s.ratio * product (fun p => ratio (max 2 p)) ps * mkRat m d ≤
    Fraction.value s.ratio * (rawValue l.price * floorProduct b.floors) at bounded
  rw [balance,← block_value] at bounded
  exact Rat.not_lt.mpr bounded (threshold live.balance.ratio.stored_pos lt)

/-- Exclude the original certified 5849 root under a level budget for
terminal endpoints and the true repeated-prime factor. All genuine donor
choices, tag charges and lower-prune comparisons are discharged inside. -/
theorem excludes {c : Config} {z m d : Nat} {stripped : Nat → Nat}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d<m)
    (budget : LevelBudget c z m d stripped) :
    ¬ Realized c z m d stripped ⟨2048,[31,223,607],Fraction.one⟩ :=
  WitegRealized5849.excludes base largeZ strict (fun _ => upper base largeZ strict budget)

#print axioms upper
#print axioms excludes
end WitegUpper5849
