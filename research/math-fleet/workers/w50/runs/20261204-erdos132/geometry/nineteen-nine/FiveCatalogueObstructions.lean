import FiveFullCatalogueData
import FiveCatalogueGramExclusions

namespace Erdos132.FiveCatalogueObstructions

open Erdos132.PatternRestriction Erdos132.ReflectedPattern
open Erdos132.FiveFullCatalogueData

set_option maxHeartbeats 0
set_option maxRecDepth 150000

theorem excluded_not_realizable : ∀ index : Fin 271, ¬ Realizable (excluded index) := by
  intro index
  fin_cases index
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9248000)
        (excluded 0) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern001.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9208200)
        (excluded 1) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern002.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x1248200)
        (excluded 2) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern003.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9248200)
        (excluded 3) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern004.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9209200)
        (excluded 4) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern005.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12489200)
        (excluded 5) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern006.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa491200)
        (excluded 6) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern007.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1128a200)
        (excluded 7) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern008.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa252200)
        (excluded 8) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern009.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9452200)
        (excluded 9) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern010.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x1040)
        (excluded 10) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern011.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12481040)
        (excluded 11) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern012.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12489040)
        (excluded 12) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern013.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12411040)
        (excluded 13) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern014.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2491040)
        (excluded 14) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern015.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491040)
        (excluded 15) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern016.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6c2040)
        (excluded 16) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern017.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9452040)
        (excluded 17) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern018.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6da040)
        (excluded 18) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern019.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x1248240)
        (excluded 19) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern020.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9248240)
        (excluded 20) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern021.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12488240)
        (excluded 21) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern022.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa490240)
        (excluded 22) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern023.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9041240)
        (excluded 23) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern024.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x8241240)
        (excluded 24) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern025.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x9241240)
        (excluded 25) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern026.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12481240)
        (excluded 26) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern027.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 2) 0x1249240)
        (excluded 27) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 2 ≤ 6),
          Fin.castLE_injective (by decide : 2 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern028.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12489240)
        (excluded 28) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern029.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9451240)
        (excluded 29) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern030.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11451240)
        (excluded 30) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern031.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11291240)
        (excluded 31) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern032.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9491240)
        (excluded 32) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern033.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2491240)
        (excluded 33) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern034.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa491240)
        (excluded 34) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern035.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491240)
        (excluded 35) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern036.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11482240)
        (excluded 36) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern037.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1124a240)
        (excluded 37) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern038.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1244a240)
        (excluded 38) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern039.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1228a240)
        (excluded 39) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern040.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa48a240)
        (excluded 40) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern041.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1248a240)
        (excluded 41) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern042.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136ca240)
        (excluded 42) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern043.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11252240)
        (excluded 43) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern044.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9452240)
        (excluded 44) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern045.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9292240)
        (excluded 45) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern046.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa492240)
        (excluded 46) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern047.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x116d2240)
        (excluded 47) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern048.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136d2240)
        (excluded 48) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern049.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xa69a240)
        (excluded 49) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern050.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136da240)
        (excluded 50) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern051.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11488440)
        (excluded 51) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern052.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2081440)
        (excluded 52) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern053.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x10481440)
        (excluded 53) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern054.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11481440)
        (excluded 54) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern055.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12449440)
        (excluded 55) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern056.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12289440)
        (excluded 56) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern057.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11489440)
        (excluded 57) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern058.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa489440)
        (excluded 58) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern059.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12489440)
        (excluded 59) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern060.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12211440)
        (excluded 60) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern061.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2411440)
        (excluded 61) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern062.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12411440)
        (excluded 62) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern063.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11251440)
        (excluded 63) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern064.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9451440)
        (excluded 64) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern065.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11451440)
        (excluded 65) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern066.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2451440)
        (excluded 66) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern067.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa451440)
        (excluded 67) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern068.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12451440)
        (excluded 68) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern069.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9091440)
        (excluded 69) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern070.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x2491440)
        (excluded 70) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern071.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa491440)
        (excluded 71) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern072.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491440)
        (excluded 72) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern073.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b691440)
        (excluded 73) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern074.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12699440)
        (excluded 74) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern075.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11242440)
        (excluded 75) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern076.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9442440)
        (excluded 76) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern077.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1244a440)
        (excluded 77) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern078.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1228a440)
        (excluded 78) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern079.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1148a440)
        (excluded 79) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern080.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa48a440)
        (excluded 80) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern081.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6ca440)
        (excluded 81) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern082.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12452440)
        (excluded 82) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern083.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x83440)
        (excluded 83) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern084.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x483440)
        (excluded 84) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern085.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12483440)
        (excluded 85) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern086.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x24883440)
        (excluded 86) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern087.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a28b440)
        (excluded 87) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern088.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a6cb440)
        (excluded 88) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern089.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12413440)
        (excluded 89) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern090.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x19453440)
        (excluded 90) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern091.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a453440)
        (excluded 91) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern092.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12493440)
        (excluded 92) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern093.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x24893440)
        (excluded 93) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern094.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b45b440)
        (excluded 94) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern095.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1265b440)
        (excluded 95) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern096.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491408)
        (excluded 96) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern097.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b691408)
        (excluded 97) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern098.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136d1408)
        (excluded 98) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern099.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12488048)
        (excluded 99) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern100.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12480248)
        (excluded 100) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern101.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9449248)
        (excluded 101) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern102.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa449248)
        (excluded 102) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern103.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12449248)
        (excluded 103) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern104.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491248)
        (excluded 104) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern105.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x92248)
        (excluded 105) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern106.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12292248)
        (excluded 106) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern107.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x11692248)
        (excluded 107) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern108.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x13692248)
        (excluded 108) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern109.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b692248)
        (excluded 109) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern110.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d2248)
        (excluded 110) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern111.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9449448)
        (excluded 111) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern112.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12489448)
        (excluded 112) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern113.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x9689448)
        (excluded 113) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern114.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12689448)
        (excluded 114) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern115.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1a8c9448)
        (excluded 115) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern116.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x91448)
        (excluded 116) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern117.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12291448)
        (excluded 117) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern118.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11491448)
        (excluded 118) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern119.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa491448)
        (excluded 119) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern120.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491448)
        (excluded 120) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern121.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b691448)
        (excluded 121) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern122.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xb459448)
        (excluded 122) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern123.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xa659448)
        (excluded 123) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern124.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a699448)
        (excluded 124) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern125.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a4d9448)
        (excluded 125) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern126.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d9448)
        (excluded 126) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern127.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x944a448)
        (excluded 127) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern128.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x964a448)
        (excluded 128) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern129.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x52448)
        (excluded 129) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern130.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12252448)
        (excluded 130) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern131.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12452448)
        (excluded 131) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern132.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12652448)
        (excluded 132) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern133.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b652448)
        (excluded 133) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern134.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9492448)
        (excluded 134) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern135.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11492448)
        (excluded 135) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern136.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x13692448)
        (excluded 136) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern137.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1349a448)
        (excluded 137) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern138.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xda448)
        (excluded 138) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern139.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x132da448)
        (excluded 139) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern140.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x134da448)
        (excluded 140) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern141.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a6da448)
        (excluded 141) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern142.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136da448)
        (excluded 142) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern143.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x198da448)
        (excluded 143) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern144.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x134d3448)
        (excluded 144) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern145.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a29b448)
        (excluded 145) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern146.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1269b448)
        (excluded 146) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern147.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a69b448)
        (excluded 147) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern148.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x94db448)
        (excluded 148) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern149.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x824a088)
        (excluded 149) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern150.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1208a088)
        (excluded 150) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern151.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1048a088)
        (excluded 151) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern152.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b0ca088)
        (excluded 152) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern153.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x186ca088)
        (excluded 153) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern154.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6ca088)
        (excluded 154) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern155.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1249a088)
        (excluded 155) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern156.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x824b088)
        (excluded 156) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern157.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x134e3088)
        (excluded 157) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern158.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa449288)
        (excluded 158) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern159.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa44a288)
        (excluded 159) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern160.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x1228a288)
        (excluded 160) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern161.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1168a288)
        (excluded 161) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern162.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4ca288)
        (excluded 162) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern163.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6ca288)
        (excluded 163) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern164.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b65a288)
        (excluded 164) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern165.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b2da288)
        (excluded 165) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern166.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xa65b288)
        (excluded 166) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern167.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x21923288)
        (excluded 167) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern168.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9248488)
        (excluded 168) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern169.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x13649488)
        (excluded 169) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern170.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11291488)
        (excluded 170) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern171.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa291488)
        (excluded 171) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern172.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12291488)
        (excluded 172) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern173.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0xa491488)
        (excluded 173) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern174.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12491488)
        (excluded 174) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern175.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b691488)
        (excluded 175) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern176.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6d1488)
        (excluded 176) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern177.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d9488)
        (excluded 177) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern178.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136d9488)
        (excluded 178) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern179.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11482488)
        (excluded 179) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern180.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xb64a488)
        (excluded 180) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern181.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1368a488)
        (excluded 181) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern182.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12052488)
        (excluded 182) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern183.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x9292488)
        (excluded 183) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern184.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x11292488)
        (excluded 184) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern185.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 3) 0x12292488)
        (excluded 185) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 3 ≤ 6),
          Fin.castLE_injective (by decide : 3 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern186.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b292488)
        (excluded 186) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern187.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a492488)
        (excluded 187) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern188.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x126d2488)
        (excluded 188) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern189.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a6d2488)
        (excluded 189) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern190.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6d2488)
        (excluded 190) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern191.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1249a488)
        (excluded 191) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern192.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1269a488)
        (excluded 192) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern193.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1289a488)
        (excluded 193) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern194.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x2489a488)
        (excluded 194) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern195.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a2da488)
        (excluded 195) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern196.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a4da488)
        (excluded 196) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern197.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x116c3488)
        (excluded 197) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern198.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x13293488)
        (excluded 198) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern199.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b293488)
        (excluded 199) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern200.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12493488)
        (excluded 200) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern201.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a493488)
        (excluded 201) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern202.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x22493488)
        (excluded 202) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern203.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x132d3488)
        (excluded 203) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern204.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b2d3488)
        (excluded 204) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern205.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d3488)
        (excluded 205) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern206.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a6d3488)
        (excluded 206) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern207.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136d3488)
        (excluded 207) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern208.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1269b488)
        (excluded 208) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern209.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x2269b488)
        (excluded 209) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern210.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x122db488)
        (excluded 210) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern211.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x132db488)
        (excluded 211) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern212.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136db488)
        (excluded 212) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern213.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b91b488)
        (excluded 213) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern214.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x138e3488)
        (excluded 214) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern215.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 6) 0x13ae3488)
        (excluded 215) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 6 ≤ 6),
          Fin.castLE_injective (by decide : 6 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern216.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b700688)
        (excluded 216) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern217.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b718688)
        (excluded 217) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern218.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xa649688)
        (excluded 218) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern219.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x12691688)
        (excluded 219) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern220.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xd1688)
        (excluded 220) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern221.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a2d1688)
        (excluded 221) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern222.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d1688)
        (excluded 222) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern223.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xa6d1688)
        (excluded 223) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern224.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a6d1688)
        (excluded 224) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern225.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6d1688)
        (excluded 225) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern226.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x118d1688)
        (excluded 226) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern227.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0xa8d1688)
        (excluded 227) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern228.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x248d1688)
        (excluded 228) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern229.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a2d9688)
        (excluded 229) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern230.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0xb64a688)
        (excluded 230) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern231.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1368a688)
        (excluded 231) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern232.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x2390a688)
        (excluded 232) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern233.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 6) 0x23b0a688)
        (excluded 233) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 6 ≤ 6),
          Fin.castLE_injective (by decide : 6 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern234.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b2d2688)
        (excluded 234) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern235.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d2688)
        (excluded 235) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern236.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6d2688)
        (excluded 236) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern237.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a29a688)
        (excluded 237) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern238.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x122da688)
        (excluded 238) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern239.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b2da688)
        (excluded 239) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern240.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6da688)
        (excluded 240) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern241.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x248da688)
        (excluded 241) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern242.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0xe2688)
        (excluded 242) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern243.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x120e2688)
        (excluded 243) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern244.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x124e2688)
        (excluded 244) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern245.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b4e2688)
        (excluded 245) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern246.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b6e2688)
        (excluded 246) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern247.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b8e2688)
        (excluded 247) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern248.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 6) 0x1bae2688)
        (excluded 248) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 6 ≤ 6),
          Fin.castLE_injective (by decide : 6 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern249.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 6) 0x2dae2688)
        (excluded 249) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 6 ≤ 6),
          Fin.castLE_injective (by decide : 6 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern250.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x23322688)
        (excluded 250) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern251.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x944b688)
        (excluded 251) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern252.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x908b688)
        (excluded 252) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern253.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1208b688)
        (excluded 253) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern254.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1328b688)
        (excluded 254) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern255.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b693688)
        (excluded 255) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern256.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b4d3688)
        (excluded 256) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern257.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x136d3688)
        (excluded 257) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern258.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b6d3688)
        (excluded 258) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern259.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x248d3688)
        (excluded 259) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern260.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x24913688)
        (excluded 260) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern261.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1b45b688)
        (excluded 261) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern262.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1329b688)
        (excluded 262) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern263.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x1a2db688)
        (excluded 263) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern264.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 4) 0x194db688)
        (excluded 264) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 4 ≤ 6),
          Fin.castLE_injective (by decide : 4 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern265.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1b4d4688)
        (excluded 265) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern266.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x234d4688)
        (excluded 266) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern267.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 6) 0x2b4d4688)
        (excluded 267) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 6 ≤ 6),
          Fin.castLE_injective (by decide : 6 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern268.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1429c688)
        (excluded 268) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern269.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0x1c29c688)
        (excluded 269) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern270.no_realization
  · let frame : Embedding
        (colour (n := 5) (k := 5) 0xa724688)
        (excluded 270) := {
        site := Function.Embedding.refl _
        colour := ⟨Fin.castLE (by decide : 5 ≤ 6),
          Fin.castLE_injective (by decide : 5 ≤ 6)⟩
        edges := by decide +kernel }
    exact forbidden_subpattern frame Erdos132.FiveCatalogueGram.Pattern271.no_realization

end Erdos132.FiveCatalogueObstructions

#print axioms Erdos132.FiveCatalogueObstructions.excluded_not_realizable
