prelude
import FactorChoiceChecker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OeisA67599Research

/-- The omitted-prime option is the neutral concatenation and product block. -/
def omittedFactor : FactorBlock := ⟨0, 0, 1, 1⟩

/-- All exponents from three through the supplied cap, plus omission. -/
def cubeFactorChoices (p cap : Nat) : List FactorBlock :=
  omittedFactor :: ((List.range (cap+1)).filter (fun e => decide (3 ≤ e))).map
    (fun e => ⟨p, e, if p<10 then 10 else 100, if e<10 then 10 else 100⟩)

/-- The complete twelve-prime support with the uniform powerful-exponent cap of 33.
Only the first two rows have a gain bound greater than one. -/
def cubeSupportRows : List FactorChoiceRow :=
  [⟨cubeFactorChoices 2 33, 25, 2⟩,
   ⟨cubeFactorChoices 3 33, 100, 27⟩,
   ⟨cubeFactorChoices 5 33, 1, 1⟩,
   ⟨cubeFactorChoices 7 33, 1, 1⟩,
   ⟨cubeFactorChoices 11 33, 1, 1⟩,
   ⟨cubeFactorChoices 13 33, 1, 1⟩,
   ⟨cubeFactorChoices 17 33, 1, 1⟩,
   ⟨cubeFactorChoices 19 33, 1, 1⟩,
   ⟨cubeFactorChoices 23 33, 1, 1⟩,
   ⟨cubeFactorChoices 29 33, 1, 1⟩,
   ⟨cubeFactorChoices 31 33, 1, 1⟩,
   ⟨cubeFactorChoices 37 33, 1, 1⟩]

/-- Every concrete option satisfies its row's exact rational gain bound. -/
theorem cube_support_rows_valid : validChoiceRows cubeSupportRows=true := by
  decide +kernel

/-- The kernel evaluates the entire soundly pruned finite search. -/
theorem cube_support_exhausted : checkFactorChoices cubeSupportRows 1 0=true := by
  decide +kernel

/-- No choice of the listed prime exponents has equal encoding and product. -/
theorem cube_support_no_fixed (xs : List FactorBlock)
    (h : FactorSelection xs cubeSupportRows) :
    factorCode xs 0 ≠ factorProduct xs := by
  simpa only [Nat.one_mul] using checked_factor_choices_exclude
    cubeSupportRows cube_support_rows_valid 1 0 cube_support_exhausted xs h

end OeisA67599Research
