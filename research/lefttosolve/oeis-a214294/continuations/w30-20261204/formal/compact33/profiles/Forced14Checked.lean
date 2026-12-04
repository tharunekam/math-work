import Forced14Check00
import Forced14Check01
import Forced14Check02
import Forced14Check03
import Forced14Check04
import Forced14Check05
import Forced14Check06
import Forced14Check07
import Forced14Check08
import Forced14Check09
import Forced14Check10
import Forced14Check11
import Forced14Check12

namespace CapDP.Forced14
open CapDP.SymbolicImage CapDP.WeightedImage

theorem table_wiring : ∀ (k : Fin 8) (j : Fin 14) (b d : Fin 3), b.val+d.val≤2 →
    index k j b d < 290 ∧ requests[index k j b d]? =
      some ⟨root k j b,root k (j.val+1) (b.val+d.val),d.val,mask k j⟩ := by decide +kernel

theorem terminal_empty : ∀ (k : Fin 8) (b : Fin 3), root k 14 b=0 := by decide +kernel

theorem initial : ∀ (k : Fin 8), Reads child (root k 0 0) (List.replicate 16 0) := by
  intro k
  fin_cases k <;> rfl

theorem certified (i : Nat) (bound : i<290) : runOne i=true := by
  by_cases h0 : i<24
  · exact blockAt 0 24 i (by omega) (by omega) checked0
  by_cases h24 : i<48
  · exact blockAt 24 24 i (by omega) (by omega) checked24
  by_cases h48 : i<72
  · exact blockAt 48 24 i (by omega) (by omega) checked48
  by_cases h72 : i<96
  · exact blockAt 72 24 i (by omega) (by omega) checked72
  by_cases h96 : i<120
  · exact blockAt 96 24 i (by omega) (by omega) checked96
  by_cases h120 : i<144
  · exact blockAt 120 24 i (by omega) (by omega) checked120
  by_cases h144 : i<168
  · exact blockAt 144 24 i (by omega) (by omega) checked144
  by_cases h168 : i<192
  · exact blockAt 168 24 i (by omega) (by omega) checked168
  by_cases h192 : i<216
  · exact blockAt 192 24 i (by omega) (by omega) checked192
  by_cases h216 : i<240
  · exact blockAt 216 24 i (by omega) (by omega) checked216
  by_cases h240 : i<264
  · exact blockAt 240 24 i (by omega) (by omega) checked240
  by_cases h264 : i<288
  · exact blockAt 264 24 i (by omega) (by omega) checked264
  exact blockAt 288 2 i (by omega) (by omega) checked288

theorem layer (k : Fin 8) (j b d : Nat) (col : j<14) (budget : b+d≤2) :
    direct child (layout (mask k j)) ⟨root k j b,root k (j+1) (b+d),0⟩ d=true := by
  obtain ⟨hi,entry⟩ := table_wiring k ⟨j,col⟩ ⟨b,by omega⟩ ⟨d,by omega⟩ budget
  have good := certified (index k j b d) hi
  unfold runOne at good
  change requests[index k j b d]?=some ⟨root k j b,root k (j+1) (b+d),d,mask k j⟩ at entry
  simpa only [entry] using good

end CapDP.Forced14
