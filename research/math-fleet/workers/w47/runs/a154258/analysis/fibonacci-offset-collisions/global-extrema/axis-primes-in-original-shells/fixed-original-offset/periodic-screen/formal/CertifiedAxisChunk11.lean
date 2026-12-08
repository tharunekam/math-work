import CertifiedAxisChunk10

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate132 : Gate := ⟨90001,12770,11250⟩
def labels132 (sq : Bool) : List ℕ := if sq then [4,188305108991996,188305108992004,282457663487996,282457663488004,470762772479996,470762772480004,659067881471996,659067881472004,753220435967996,753220435968004,941525544959996] else [3,188305108992003,376610217983997,376610217984003,564915326975997,564915326976003,753220435967997,941525544959997]
private theorem step132 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels131 sq)
    (allowed : gate132.admits sq n) : n%941525544960000∈labels132 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels131 sq) (by decide) (by decide) gate132 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate133 : Gate := ⟨562501,235472,11250⟩
def labels133 (sq : Bool) : List ℕ := if sq then [4,188305108991996,188305108992004,282457663487996,282457663488004,470762772479996,470762772480004,659067881471996,659067881472004,753220435967996,753220435968004,941525544959996] else [3,188305108992003,376610217984003,564915326975997,753220435967997,941525544959997]
private theorem step133 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels132 sq)
    (allowed : gate133.admits sq n) : n%941525544960000∈labels133 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels132 sq) (by decide) (by decide) gate133 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate134 : Gate := ⟨13751,6584,13750⟩
def labels134 (sq : Bool) : List ℕ := if sq then [4,188305108992004,282457663487996,470762772479996,470762772480004,659067881472004,753220435967996,941525544959996] else [3,188305108992003,376610217984003,564915326975997,753220435967997,941525544959997]
private theorem step134 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels133 sq)
    (allowed : gate134.admits sq n) : n%941525544960000∈labels134 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels133 sq) (by decide) (by decide) gate134 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate135 : Gate := ⟨26251,3385,26250⟩
def labels135 (sq : Bool) : List ℕ := if sq then [4,188305108992004,282457663487996,470762772479996,470762772480004,659067881472004,753220435967996,941525544959996] else [3,188305108992003,753220435967997,941525544959997]
private theorem step135 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels134 sq)
    (allowed : gate135.admits sq n) : n%941525544960000∈labels135 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels134 sq) (by decide) (by decide) gate135 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate136 : Gate := ⟨70001,24765,35000⟩
def labels136 (sq : Bool) : List ℕ := if sq then [4,188305108992004,282457663487996,470762772479996,470762772480004,659067881472004,753220435967996,941525544959996] else [3,941525544959997]
private theorem step136 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels135 sq)
    (allowed : gate136.admits sq n) : n%941525544960000∈labels136 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels135 sq) (by decide) (by decide) gate136 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate137 : Gate := ⟨122501,73467,61250⟩
def labels137 (sq : Bool) : List ℕ := if sq then [4,470762772479996,470762772480004,941525544959996] else [3,941525544959997]
private theorem step137 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels136 sq)
    (allowed : gate137.admits sq n) : n%941525544960000∈labels137 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels136 sq) (by decide) (by decide) gate137 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate138 : Gate := ⟨37501,19732,37500⟩
def labels138 (sq : Bool) : List ℕ := if sq then [4,470762772479996,470762772480004,941525544959996,941525544960004,1412288317439996,1412288317440004,1883051089919996,1883051089920004,2353813862399996,2353813862400004,2824576634879996,2824576634880004,3295339407359996,3295339407360004,3766102179839996,3766102179840004,4236864952319996,4236864952320004,4707627724799996] else [3,941525544959997,941525544960003,1883051089920003,2824576634879997,3766102179839997,3766102179840003,4707627724799997]
private theorem step138 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels137 sq)
    (allowed : gate138.admits sq n) : n%4707627724800000∈labels138 sq := by
  apply filtered_step (D:=941525544960000) (e:=5) (old:=labels137 sq) (by decide) (by decide) gate138 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate139 : Gate := ⟨112501,84964,56250⟩
def labels139 (sq : Bool) : List ℕ := if sq then [4,470762772479996,470762772480004,941525544959996,941525544960004,1412288317439996,1412288317440004,1883051089919996,1883051089920004,2353813862399996,2353813862400004,2824576634879996,2824576634880004,3295339407359996,3295339407360004,3766102179839996,3766102179840004,4236864952319996,4236864952320004,4707627724799996] else [3,941525544959997,1883051089920003,2824576634879997,3766102179840003,4707627724799997]
private theorem step139 {n : ℕ} (sq : Bool) (prev : n%4707627724800000∈labels138 sq)
    (allowed : gate139.admits sq n) : n%4707627724800000∈labels139 sq := by
  apply filtered_step (D:=4707627724800000) (e:=1) (old:=labels138 sq) (by decide) (by decide) gate139 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate140 : Gate := ⟨281251,196172,56250⟩
def labels140 (sq : Bool) : List ℕ := if sq then [4,470762772480004,941525544959996,941525544960004,1412288317439996,1412288317440004,1883051089919996,2353813862399996,2353813862400004,2824576634880004,3295339407359996,3295339407360004,3766102179839996,3766102179840004,4236864952319996,4707627724799996] else [3,941525544959997,1883051089920003,2824576634879997,3766102179840003,4707627724799997]
private theorem step140 {n : ℕ} (sq : Bool) (prev : n%4707627724800000∈labels139 sq)
    (allowed : gate140.admits sq n) : n%4707627724800000∈labels140 sq := by
  apply filtered_step (D:=4707627724800000) (e:=1) (old:=labels139 sq) (by decide) (by decide) gate140 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate141 : Gate := ⟨131251,48990,131250⟩
def labels141 (sq : Bool) : List ℕ := if sq then [4,470762772480004,941525544959996,941525544960004,1412288317439996,1412288317440004,1883051089919996,2353813862399996,2353813862400004,2824576634880004,3295339407359996,3295339407360004,3766102179839996,3766102179840004,4236864952319996,4707627724799996] else [3,1883051089920003,2824576634879997,4707627724799997]
private theorem step141 {n : ℕ} (sq : Bool) (prev : n%4707627724800000∈labels140 sq)
    (allowed : gate141.admits sq n) : n%4707627724800000∈labels141 sq := by
  apply filtered_step (D:=4707627724800000) (e:=1) (old:=labels140 sq) (by decide) (by decide) gate141 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate142 : Gate := ⟨525001,509709,131250⟩
def labels142 (sq : Bool) : List ℕ := if sq then [4,941525544959996,941525544960004,1412288317439996,1412288317440004,2353813862399996,2353813862400004,3295339407359996,3295339407360004,3766102179839996,3766102179840004,4707627724799996] else [3,1883051089920003,2824576634879997,4707627724799997]
private theorem step142 {n : ℕ} (sq : Bool) (prev : n%4707627724800000∈labels141 sq)
    (allowed : gate142.admits sq n) : n%4707627724800000∈labels142 sq := by
  apply filtered_step (D:=4707627724800000) (e:=1) (old:=labels141 sq) (by decide) (by decide) gate142 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate143 : Gate := ⟨150001,69549,150000⟩
def labels143 (sq : Bool) : List ℕ := if sq then [4,941525544960004,1412288317439996,2353813862399996,2353813862400004,3295339407360004,3766102179839996,4707627724799996] else [3,1883051089920003,2824576634879997,4707627724799997]
private theorem step143 {n : ℕ} (sq : Bool) (prev : n%4707627724800000∈labels142 sq)
    (allowed : gate143.admits sq n) : n%4707627724800000∈labels143 sq := by
  apply filtered_step (D:=4707627724800000) (e:=1) (old:=labels142 sq) (by decide) (by decide) gate143 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates11 : List Gate := [gate132,gate133,gate134,gate135,gate136,gate137,gate138,gate139,gate140,gate141,gate142,gate143]

theorem part11 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels131 sq)
    (ok : ∀ g∈gates11,g.admits sq n) : n%4707627724800000∈labels143 sq := by
  have u132 := step132 sq prev (ok gate132 (by decide +kernel))
  have u133 := step133 sq u132 (ok gate133 (by decide +kernel))
  have u134 := step134 sq u133 (ok gate134 (by decide +kernel))
  have u135 := step135 sq u134 (ok gate135 (by decide +kernel))
  have u136 := step136 sq u135 (ok gate136 (by decide +kernel))
  have u137 := step137 sq u136 (ok gate137 (by decide +kernel))
  have u138 := step138 sq u137 (ok gate138 (by decide +kernel))
  have u139 := step139 sq u138 (ok gate139 (by decide +kernel))
  have u140 := step140 sq u139 (ok gate140 (by decide +kernel))
  have u141 := step141 sq u140 (ok gate141 (by decide +kernel))
  have u142 := step142 sq u141 (ok gate142 (by decide +kernel))
  have u143 := step143 sq u142 (ok gate143 (by decide +kernel))
  exact u143

end A154258.AxisDoubling.Seed
