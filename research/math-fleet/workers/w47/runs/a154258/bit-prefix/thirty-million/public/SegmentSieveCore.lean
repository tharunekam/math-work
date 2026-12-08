module

public import GeometricMask
public import CorePrefix
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.PrimeMask

def wheel : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def keepDivisor (q : Nat) : Bool :=
  decide (2 ≤ q) && wheel.all (fun d => q == d || q % d != 0)

def divisorsBelow (qs : Nat) : List Nat := (List.range qs).filter keepDivisor

def testPrime (flags origin width q : Nat) : Bool :=
  let k := ((width+q)/q+1).log2+1
  let periodic := (2^(q*2^k)-1)/(2^q-1)
  decide (width+q < q*2^k ∧ flags &&& (periodic >>> (origin%q)) = 0)

/-- A marked bit excludes every physically tested divisor of the translated integer. -/
theorem no_tested_divisor {flags origin width qs j q : Nat} (pos : 0 < q)
    (member : q ∈ divisorsBelow qs) (within : j ≤ width)
    (checks : (divisorsBelow qs).all (testPrime flags origin width) = true)
    (marked : flags.testBit j = true) : ¬ q ∣ origin+j := by
  intro divides
  have check := List.all_eq_true.mp checks q member
  simp only [testPrime, decide_eq_true_eq, ← mask_eq_div pos] at check
  let k := ((width+q)/q+1).log2+1
  have limit : width+q < q*2^k := check.1
  have smaller : origin%q < q := Nat.mod_lt _ pos
  have localDvd : q ∣ (origin%q+j) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd divides
  have maskbit : (mask q k).testBit (origin%q+j) = true :=
    (testBit_mask_of_lt pos (show origin%q+j < q*2^k by omega)).2 localDvd
  have bit := congrArg (fun m : Nat => m.testBit j) check.2
  change (flags &&& (mask q k >>> (origin%q))).testBit j = (0 : Nat).testBit j at bit
  simp [Nat.testBit_and, Nat.testBit_shiftRight, marked, maskbit] at bit

def coverTest (flags lower upper : Nat) (rows : List (Nat × Nat × Nat)) : Bool :=
  let union := shiftedUnion flags (rows.map Prod.fst)
  decide (((union ||| (2^lower-1)) &&& (2^(upper+1)-1)) = 2^(upper+1)-1)

def rowBudget (limit : Nat) (rows : List (Nat × Nat × Nat)) : Bool :=
  rows.all fun r => Core.rowTest r && decide (r.1 ≤ limit)

#print axioms no_tested_divisor
end A154258.SegmentedPrimeCover
