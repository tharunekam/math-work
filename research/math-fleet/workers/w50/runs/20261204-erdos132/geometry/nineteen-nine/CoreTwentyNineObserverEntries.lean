import PhysicalCatalogueTransport
import CoreTwentyNineQuadraticBound
import CoreTwentyNineQuarticBound
import CoreTwentyNineSingleGramPage00
import CoreTwentyNineSingleGramPage01
import CoreTwentyNineSingleGramPage02
import CoreTwentyNineSingleGramPage03
import CoreTwentyNineSingleGramPage04
import CoreTwentyNineSingleGramPage05
import CoreTwentyNineSingleGramPage06
import CoreTwentyNineHigherExclusions

namespace Erdos132.CoreTwentyNineObserverEntries

open Erdos132.PlanarGram Erdos132.ReflectedPattern Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport
open scoped Classical

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def targetWord : Fin 141 → Nat := ![0x2a69ba17a3281000, 0x2a69ba17a3289000, 0x5c71b21623291000, 0x5c61ba1623291000, 0x5871ba1623291000, 0x6c61b61623291000, 0x6871b61623291000, 0xc71b61723291000, 0x5c41ba1723291000, 0x5071ba1723291000, 0x6c41b61723291000, 0x6071b61723291000, 0xc61ba1763291000, 0x871ba1763291000, 0x2c71b61763291000, 0x3c71b61763291000, 0x6861b61763291000, 0x6841ba1763291000, 0x6061ba1763291000, 0x1a69ba17a3291000, 0x2a69ba17a3291000, 0x4a69ba17a3291000, 0x5041ba17a3291000, 0x5841ba17a3291000, 0x5249ba17a3291000, 0x5451ba17a3291000, 0x5659ba17a3291000, 0x5c71aa16a3299000, 0x2c71b61763299000, 0x2a69ba17a3299000, 0x5451ba17a3299000, 0x2c71b616232a1000, 0x5c51ba16232a1000, 0x5471ba16232a1000, 0x6c51b616232a1000, 0x6471b616232a1000, 0x6a69aa16a32a1000, 0xc51ba17632a1000, 0x471ba17632a1000, 0x2c41ba17632a1000, 0x2071ba17632a1000, 0x6451b617632a1000, 0x6441ba17632a1000, 0x6051ba17632a1000, 0x5441ba17a32a1000, 0x2c71a216232a9000, 0x2c71b216232a9000, 0x2c61ba16232a9000, 0x2871ba16232a9000, 0x6c51b216232a9000, 0x6471b216232a9000, 0x6851ba16232a9000, 0x6461ba16232a9000, 0x1c71aa16a32a9000, 0x3c71aa16a32a9000, 0x4c71aa16a32a9000, 0x5c71aa16a32a9000, 0x6861aa16a32a9000, 0xc51ba17232a9000, 0x471ba17232a9000, 0x2c41ba17232a9000, 0x2c59ba17232a9000, 0x2071ba17232a9000, 0x6451b217232a9000, 0x6441ba17232a9000, 0x6051ba17232a9000, 0x851ba17a32a9000, 0x1451ba17a32a9000, 0x2041ba17a32a9000, 0x2841ba17a32a9000, 0x2659ba17a32a9000, 0x2a69ba17a32a9000, 0x3451ba17a32a9000, 0x5451ba17a32a9000, 0x2c61b616232b1000, 0x2871b616232b1000, 0x5c51b216232b1000, 0x5471b216232b1000, 0x5851ba16232b1000, 0x5461ba16232b1000, 0x6851b616232b1000, 0x6461b616232b1000, 0xa69aa16a32b1000, 0x5c71aa16a32b1000, 0x6a69aa16a32b1000, 0xc51b617232b1000, 0x471b617232b1000, 0x2c41b617232b1000, 0x2059b617232b1000, 0x2c59b617232b1000, 0x2071b617232b1000, 0x5441ba17232b1000, 0x5051ba17232b1000, 0x6441b617232b1000, 0x6051b617232b1000, 0x851ba17632b1000, 0x461ba17632b1000, 0x2041b617632b1000, 0x2c71b617632b1000, 0x2841ba17632b1000, 0x2061ba17632b1000, 0x6451b617632b1000, 0x5c71aa16a3281000, 0x5c71aa16a3289000, 0x2c71b61763289000, 0x5451ba17a3289000, 0x5c71a21623291000, 0x5c71a61663291000, 0x5c71aa16a3291000, 0x5c71ae16e3291000, 0x5c71b21723291000, 0xc71b61763291000, 0x1c71b61763291000, 0x4c71b61763291000, 0x5c71b61763291000, 0x6c71b61763291000, 0xa69ba17a3291000, 0x5861ba17a3291000, 0x5a69ba17a3291000, 0x5c71aa16a32a1000, 0x2c71b617632a1000, 0x2a69ba17a32a1000, 0x5451ba17a32a1000, 0x2c71a616632a9000, 0xc71aa16a32a9000, 0x2c71aa16a32a9000, 0x6c71aa16a32a9000, 0x2c71ae16e32a9000, 0x2c71b617632a9000, 0x451ba17a32a9000, 0x2249ba17a32a9000, 0x2451ba17a32a9000, 0x2861ba17a32a9000, 0x4451ba17a32a9000, 0x6451ba17a32a9000, 0x5451a216232b1000, 0x451b617632b1000, 0x2a69ba17a32b1000, 0x5451ba17a32b1000, 0x6449b61663281000, 0x6651b616e3281000]

def entryWord : Fin 208 → Nat := ![0x6449b61663281000, 0x5c71aa16a3281000, 0x6651b616e3281000, 0x6251a61763281000, 0x6459ae1763281000, 0x2a69ba17a3281000, 0x5c71aa16a3289000, 0x2c71b61763289000, 0x5451ba17a3289000, 0x2a69ba17a3289000, 0x5c71a21623291000, 0x5c71b21623291000, 0x6c61b61623291000, 0x6871b61623291000, 0x5c61ba1623291000, 0x5871ba1623291000, 0x5c71a61663291000, 0x5c71aa16a3291000, 0x5c71ae16e3291000, 0x5c71a21723291000, 0x5c71b21723291000, 0x6c41b61723291000, 0x6071b61723291000, 0xc71b61723291000, 0x5c41ba1723291000, 0x5071ba1723291000, 0x6c61a21763291000, 0x6871a21763291000, 0x6c41b21763291000, 0x6071b21763291000, 0xc71b21763291000, 0x6861b61763291000, 0xc71b61763291000, 0x1c71b61763291000, 0x2c71b61763291000, 0x3c71b61763291000, 0x4c71b61763291000, 0x5c71b61763291000, 0x6c71b61763291000, 0x6841ba1763291000, 0x6061ba1763291000, 0xc61ba1763291000, 0x871ba1763291000, 0x5c61a217a3291000, 0x5871a217a3291000, 0x5c41b217a3291000, 0x5071b217a3291000, 0x6841b617a3291000, 0x6061b617a3291000, 0xc61b617a3291000, 0x871b617a3291000, 0x5041ba17a3291000, 0x5841ba17a3291000, 0x5249ba17a3291000, 0x5451ba17a3291000, 0x5659ba17a3291000, 0x5061ba17a3291000, 0x5861ba17a3291000, 0xa69ba17a3291000, 0x1a69ba17a3291000, 0x2a69ba17a3291000, 0x4a69ba17a3291000, 0x5a69ba17a3291000, 0x5c71aa16a3299000, 0x2c71b61763299000, 0x5451ba17a3299000, 0x2a69ba17a3299000, 0x6c51b616232a1000, 0x6471b616232a1000, 0x2c71b616232a1000, 0x5c51ba16232a1000, 0x5471ba16232a1000, 0x6a69aa16a32a1000, 0x5c71aa16a32a1000, 0x6c51a217632a1000, 0x6471a217632a1000, 0x2c71a217632a1000, 0x6451b617632a1000, 0x2c71b617632a1000, 0x6441ba17632a1000, 0x2c41ba17632a1000, 0x6051ba17632a1000, 0xc51ba17632a1000, 0x2071ba17632a1000, 0x471ba17632a1000, 0x5c51a217a32a1000, 0x5471a217a32a1000, 0x6441b617a32a1000, 0x2c41b617a32a1000, 0x6051b617a32a1000, 0xc51b617a32a1000, 0x2071b617a32a1000, 0x471b617a32a1000, 0x5441ba17a32a1000, 0x5051ba17a32a1000, 0x5451ba17a32a1000, 0x2a69ba17a32a1000, 0x2c71a216232a9000, 0x6c51b216232a9000, 0x6471b216232a9000, 0x2c71b216232a9000, 0x6851ba16232a9000, 0x6461ba16232a9000, 0x2c61ba16232a9000, 0x2871ba16232a9000, 0x2c71a616632a9000, 0x6861aa16a32a9000, 0xc71aa16a32a9000, 0x1c71aa16a32a9000, 0x2c71aa16a32a9000, 0x3c71aa16a32a9000, 0x4c71aa16a32a9000, 0x5c71aa16a32a9000, 0x6c71aa16a32a9000, 0x2c71ae16e32a9000, 0x6c51a217232a9000, 0x6471a217232a9000, 0x2c71a217232a9000, 0x6451b217232a9000, 0x6441ba17232a9000, 0x2c41ba17232a9000, 0x6051ba17232a9000, 0xc51ba17232a9000, 0x2c59ba17232a9000, 0x2071ba17232a9000, 0x471ba17232a9000, 0x2c71b617632a9000, 0x6851a217a32a9000, 0x6461a217a32a9000, 0x2c61a217a32a9000, 0x2871a217a32a9000, 0x6441b217a32a9000, 0x2c41b217a32a9000, 0x6051b217a32a9000, 0xc51b217a32a9000, 0x2071b217a32a9000, 0x471b217a32a9000, 0x2671b217a32a9000, 0x2041ba17a32a9000, 0x2841ba17a32a9000, 0x2249ba17a32a9000, 0x451ba17a32a9000, 0x1451ba17a32a9000, 0x2451ba17a32a9000, 0x3451ba17a32a9000, 0x4451ba17a32a9000, 0x5451ba17a32a9000, 0x6451ba17a32a9000, 0x851ba17a32a9000, 0x2659ba17a32a9000, 0x2061ba17a32a9000, 0x461ba17a32a9000, 0x2861ba17a32a9000, 0x2a69ba17a32a9000, 0x5451a216232b1000, 0x5c51b216232b1000, 0x5471b216232b1000, 0x6851b616232b1000, 0x6461b616232b1000, 0x2c61b616232b1000, 0x2871b616232b1000, 0x5851ba16232b1000, 0x5461ba16232b1000, 0xa69aa16a32b1000, 0x6a69aa16a32b1000, 0x5c71aa16a32b1000, 0x5c51a217232b1000, 0x5471a217232b1000, 0x6441b617232b1000, 0x2c41b617232b1000, 0x6051b617232b1000, 0xc51b617232b1000, 0x2059b617232b1000, 0x2c59b617232b1000, 0x2071b617232b1000, 0x471b617232b1000, 0x5441ba17232b1000, 0x5051ba17232b1000, 0x6851a217632b1000, 0x6461a217632b1000, 0x2c61a217632b1000, 0x2871a217632b1000, 0x6441b217632b1000, 0x2641b217632b1000, 0x2c41b217632b1000, 0x6051b217632b1000, 0xc51b217632b1000, 0x2071b217632b1000, 0x471b217632b1000, 0x2671b217632b1000, 0x2041b617632b1000, 0x451b617632b1000, 0x6451b617632b1000, 0x2c71b617632b1000, 0x2841ba17632b1000, 0x851ba17632b1000, 0x2061ba17632b1000, 0x461ba17632b1000, 0x5851a217a32b1000, 0x5461a217a32b1000, 0x5441b217a32b1000, 0x5051b217a32b1000, 0x2841b617a32b1000, 0x851b617a32b1000, 0x2061b617a32b1000, 0x461b617a32b1000, 0x5451ba17a32b1000, 0x2a69ba17a32b1000]

def choice : Fin 208 → Fin 141 := ![139, 102, 140, 139, 140, 0, 103, 104, 105, 1, 106, 2, 5, 6, 3, 4, 107, 108, 109, 2, 110, 10, 11, 7, 8, 9, 6, 5, 11, 10, 7, 16, 111, 112, 14, 15, 113, 114, 115, 17, 18, 12, 13, 4, 3, 9, 8, 18, 17, 13, 12, 22, 23, 24, 25, 26, 23, 117, 116, 19, 20, 21, 118, 27, 28, 30, 29, 34, 35, 31, 32, 33, 36, 119, 35, 34, 31, 41, 120, 42, 39, 43, 37, 40, 38, 33, 32, 43, 40, 42, 38, 39, 37, 44, 44, 122, 121, 45, 49, 50, 46, 51, 52, 47, 48, 123, 57, 124, 53, 125, 54, 55, 56, 126, 127, 50, 49, 46, 63, 64, 60, 65, 58, 61, 62, 59, 128, 52, 51, 48, 47, 65, 62, 64, 59, 60, 58, 61, 68, 69, 130, 129, 67, 131, 72, 133, 73, 134, 66, 70, 69, 66, 132, 71, 135, 76, 77, 80, 81, 74, 75, 78, 79, 82, 84, 83, 77, 76, 93, 87, 94, 85, 88, 89, 90, 86, 91, 92, 81, 80, 75, 74, 94, 88, 90, 93, 86, 87, 85, 89, 97, 136, 101, 98, 99, 95, 100, 96, 79, 78, 92, 91, 100, 96, 99, 95, 138, 137]

def mirrored : Fin 208 → Bool := ![false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false]

def targets (i : Fin 141) : Colouring 7 7 := colour (targetWord i)
def entries (i : Fin 208) : Colouring 7 7 := colour (entryWord i)

def pin : Fin 7 → Fin 7 := ![0, 2, 1, 4, 3, 5, 6]
private theorem pin_injective : Function.Injective pin := by decide +kernel

def site (i : Fin 208) : Fin 7 ↪ Fin 7 :=
  if mirrored i then ⟨pin, pin_injective⟩ else Function.Embedding.refl _

private theorem edge_agrees : ∀ e : Fin 208, ∀ i j : Fin 7, i ≠ j →
    label (entries e) (site e i) (site e j) = label (targets (choice e)) i j := by
  decide +kernel

/-- Every retained profile relabels to one exact algebraic or finite-field target. -/
def embedding (e : Fin 208) : Embedding (targets (choice e)) (entries e) where
  site := site e
  colour := Function.Embedding.refl _
  edges := edge_agrees e

theorem targets_excluded (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ∀ i : Fin 141, ¬ Contains board (targets i) := by
  intro i
  fin_cases i
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes066552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes166552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes204665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes206465.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes206645.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes205466.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes205646.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes246065.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes246605.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245066.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245606.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256460.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256640.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255663.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255446.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256046.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256406.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266551.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266554.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266005.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266045.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266115.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266335.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes322665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes355662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes366552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes366225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes406265.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes406625.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405266.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405626.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes422556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes455226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes466025.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes500662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506462.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506642.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504266.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504626.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506246.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506426.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522663.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522664.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522446.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546362.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes544226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566240.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566221.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566002.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566042.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566332.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566223.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605462.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605642.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes604265.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes604625.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes606245.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes606425.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605246.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605426.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622550.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645302.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645362.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes646025.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes646205.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656240.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656420.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655002.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656042.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656402.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes022665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes122665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes155662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes166225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes200665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes211665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes222665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes233665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes244665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255664.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255666.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266550.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266445.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266555.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes422665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes455662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes466552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes466225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes511662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522666.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes533662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes555662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566220.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566112.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566222.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566442.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566224.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes600225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes655220.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes666552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes666225.no_realization (realizable actual)
  · exact Erdos132.CoreTwentyNineQuadraticBound.excludes_nine board large few
  · exact Erdos132.CoreTwentyNineQuarticBound.excludes_nine board large few

/-- All208 listed seven-site entries are impossible in a nine-or-larger
board with at most seven distances. The catalogue-membership step is separate. -/
theorem entries_excluded (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (entry : Fin 208) : ¬ Contains board (entries entry) := by
  intro actual
  exact targets_excluded board large few (choice entry)
    (Erdos132.PhysicalCatalogueTransport.restrict (embedding entry) actual)

end Erdos132.CoreTwentyNineObserverEntries

#print axioms Erdos132.CoreTwentyNineObserverEntries.embedding
#print axioms Erdos132.CoreTwentyNineObserverEntries.targets_excluded
#print axioms Erdos132.CoreTwentyNineObserverEntries.entries_excluded
