import Support53791Checked
import Support53791Euler

namespace Erdos1052.Support53791.Instance

private theorem complementCover (top blocked : Nat) :
    Sub top ((top ^^^ blocked) ||| blocked) := by
  apply sub_iff.mpr
  intro i hi
  unfold Has at *
  simp only [Nat.testBit_or, Nat.testBit_xor, hi]
  cases blocked.testBit i <;> rfl

/-- For an arbitrary actual support on the catalogue, direct supplier laws
and the physical Euler witness force its entire low-prime mask into nine rows. -/
theorem classification_of_rules {actual : Nat} (covered : Sub actual (2^primes.length-1))
    (rules : RuleSound actual initial blocked need ban down) (euler : PhysicalEuler primes actual) :
    actual &&& low ∈ patterns := by
  apply Tree.classifies rules (physicalGates euler) tree _ tree_checked
  apply root_between rules covered tree
  · rw [tree_lo]
    exact sub_iff.mpr fun _ h => h
  · rw [tree_hi]
    exact complementCover _ _

/-- The rows here are literal lists of prime values, including the baseline. -/
theorem numerical_of_rules {actual : Nat} (covered : Sub actual (2^primes.length-1))
    (rules : RuleSound actual initial blocked need ban down) (euler : PhysicalEuler primes actual) :
    smallPrimes primes (actual &&& low) ∈ physicalPatterns := by
  rw [← decoded_patterns]
  exact List.mem_map.mpr ⟨_, classification_of_rules covered rules euler, rfl⟩

theorem forced_of_rules {actual p : Nat} (covered : Sub actual (2^primes.length-1))
    (rules : RuleSound actual initial blocked need ban down) (euler : PhysicalEuler primes actual)
    (hp : p ∈ forcedValues) : p ∈ smallPrimes primes (actual &&& low) :=
  forced_in_row (classification_of_rules covered rules euler) hp

end Erdos1052.Support53791.Instance
