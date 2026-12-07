prelude
import FactorListBound

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OeisA67599Research

/-- Mixed-radix exponents for the 384 divisors of 19,399,380. -/
def cubicCaseFactors (i : Fin 384) : List (Nat × Nat) :=
  let j := i.val / 3
  [(2, i.val % 3), (3, j % 2), (5, j / 2 % 2), (7, j / 4 % 2),
   (11, j / 8 % 2), (13, j / 16 % 2), (17, j / 32 % 2), (19, j / 64 % 2)]

def cubicCaseBase (i : Fin 384) : Nat :=
  (cubicCaseFactors i).foldl (fun m x => m * x.1 ^ x.2) 1

def cubicCaseBlocks (i : Fin 384) : List FactorBlock :=
  (cubicCaseFactors i).filterMap fun x =>
    if x.2 = 0 then none
    else some ⟨x.1, 3 * x.2, if x.1 < 10 then 10 else 100, 10⟩

def increasingCubeBases : List Nat :=
  [2, 3, 6, 10, 12, 22, 26, 30, 42, 60, 66, 78, 102, 110, 114, 130, 132, 210, 330, 390, 462, 510, 546, 570, 858, 1122, 1254, 1326, 2310, 2730, 4290, 5610, 6006]

/-- Every table row represents the cube of its base; none is fixed, and this
list records exactly which rows have a strictly larger decimal code. -/
theorem cubic_exception_table :
    ∀ i : Fin 384,
      factorProduct (cubicCaseBlocks i) = cubicCaseBase i ^ 3 ∧
      factorCode (cubicCaseBlocks i) 0 ≠ factorProduct (cubicCaseBlocks i) ∧
      (factorProduct (cubicCaseBlocks i) < factorCode (cubicCaseBlocks i) 0 ↔
        cubicCaseBase i ∈ increasingCubeBases) := by
  decide +kernel

end OeisA67599Research
