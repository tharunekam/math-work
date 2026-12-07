import BoundedTables
import FiniteRowsSemantic
import E19PaletteLayer00
import E19PaletteLayer01
import E19PaletteLayer02
import E19PaletteLayer03
import E19PaletteLayer04
import E19PaletteLayer05
import E19PaletteLayer06
import E19Closure00
import E19Closure01
import E19Closure02
import DirectClosure03
import DirectClosure04
import DirectClosure05
namespace EFL11.Checked6
open EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge E19Data E19Enum
def table : Nat → Array State
  | 0 => states00
  | 1 => states01
  | 2 => states02
  | 3 => states03
  | 4 => states04
  | 5 => states05
  | 6 => states06
  | _ => #[]

theorem all_palettes (P : Finset Block) (hP : packing P) (bound : P.card ≤ 6) : hasPalette P := by
  apply bounded_tables 6 table _ _ _ P hP bound
  · decide +kernel
  · intro d j s hd row i valid
    interval_cases d
    · exact KernelStep.at_checked_row _ _ _ closure00 j s row i valid
    · exact KernelStep.at_checked_row _ _ _ closure01 j s row i valid
    · exact KernelStep.at_checked_row _ _ _ closure02 j s row i valid
    · exact direct_closure03 j s row i valid
    · exact direct_closure04 j s row i valid
    · exact direct_closure05 j s row i valid
  · intro d j s hd row
    interval_cases d
    · exact words_sound 0 words00 words00_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 1 words01 words01_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 2 words02 words02_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 3 words03 words03_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 4 words04 words04_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 5 words05 words05_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 6 words06 words06_all_ok s (Array.mem_of_getElem? row)

theorem color_all_families (L : Finset Block) (low : ∀ E ∈ L, 2 ≤ E.card)
    (lin : ∀ E ∈ L, ∀ G ∈ L, E ≠ G → (E ∩ G).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) (bound : (triples L).card ≤ 6) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  palette_completes L low lin (all_palettes _ (extracted_packing L lin rank) bound)
#print axioms color_all_families
end EFL11.Checked6
