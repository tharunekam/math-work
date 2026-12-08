import CertifiedAxisChunk07

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate096 : Gate := ⟨319489,319485,319488⟩
def labels096 (sq : Bool) : List ℕ := if sq then [4,37362124796,37362124804,74724249596,74724249604,112086374396,112086374404,149448499196] else [3,149448499197]
private theorem step096 {n : ℕ} (sq : Bool) (prev : n%74724249600∈labels095 sq)
    (allowed : gate096.admits sq n) : n%149448499200∈labels096 sq := by
  apply filtered_step (D:=74724249600) (e:=2) (old:=labels095 sq) (by decide) (by decide) gate096 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate097 : Gate := ⟨585727,234272,1171456⟩
def labels097 (sq : Bool) : List ℕ := if sq then [4,74724249596,74724249604,149448499196] else [3,149448499197]
private theorem step097 {n : ℕ} (sq : Bool) (prev : n%149448499200∈labels096 sq)
    (allowed : gate097.admits sq n) : n%149448499200∈labels097 sq := by
  apply filtered_step (D:=149448499200) (e:=1) (old:=labels096 sq) (by decide) (by decide) gate097 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate098 : Gate := ⟨73727,29472,147456⟩
def labels098 (sq : Bool) : List ℕ := if sq then [4,149448499196,149448499204,298896998396] else [3,149448499197,149448499203,298896998397]
private theorem step098 {n : ℕ} (sq : Bool) (prev : n%149448499200∈labels097 sq)
    (allowed : gate098.admits sq n) : n%298896998400∈labels098 sq := by
  apply filtered_step (D:=149448499200) (e:=2) (old:=labels097 sq) (by decide) (by decide) gate098 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate099 : Gate := ⟨114689,114685,114688⟩
def labels099 (sq : Bool) : List ℕ := if sq then [4,149448499196,149448499204,298896998396] else [3,298896998397]
private theorem step099 {n : ℕ} (sq : Bool) (prev : n%298896998400∈labels098 sq)
    (allowed : gate099.admits sq n) : n%298896998400∈labels099 sq := by
  apply filtered_step (D:=298896998400) (e:=1) (old:=labels098 sq) (by decide) (by decide) gate099 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate100 : Gate := ⟨163841,163837,163840⟩
def labels100 (sq : Bool) : List ℕ := if sq then [4,149448499196,149448499204,298896998396,298896998404,448345497596,448345497604,597793996796] else [3,597793996797]
private theorem step100 {n : ℕ} (sq : Bool) (prev : n%298896998400∈labels099 sq)
    (allowed : gate100.admits sq n) : n%597793996800∈labels100 sq := by
  apply filtered_step (D:=298896998400) (e:=2) (old:=labels099 sq) (by decide) (by decide) gate100 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate101 : Gate := ⟨1146881,917486,163840⟩
def labels101 (sq : Bool) : List ℕ := if sq then [4,298896998396,298896998404,597793996796] else [3,597793996797]
private theorem step101 {n : ℕ} (sq : Bool) (prev : n%597793996800∈labels100 sq)
    (allowed : gate101.admits sq n) : n%597793996800∈labels101 sq := by
  apply filtered_step (D:=597793996800) (e:=1) (old:=labels100 sq) (by decide) (by decide) gate101 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate102 : Gate := ⟨8747,793,17496⟩
def labels102 (sq : Bool) : List ℕ := if sq then [4,298896998396,597793996804,896690995196,896690995204,1195587993596,1494484992004,1793381990396] else [3,597793996797,597793996803,1195587993597,1195587993603,1793381990397]
private theorem step102 {n : ℕ} (sq : Bool) (prev : n%597793996800∈labels101 sq)
    (allowed : gate102.admits sq n) : n%1793381990400∈labels102 sq := by
  apply filtered_step (D:=597793996800) (e:=3) (old:=labels101 sq) (by decide) (by decide) gate102 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate103 : Gate := ⟨87481,27162,21870⟩
def labels103 (sq : Bool) : List ℕ := if sq then [4,298896998396,597793996804,896690995196,896690995204,1195587993596,1494484992004,1793381990396] else [3,597793996803,1195587993597,1793381990397]
private theorem step103 {n : ℕ} (sq : Bool) (prev : n%1793381990400∈labels102 sq)
    (allowed : gate103.admits sq n) : n%1793381990400∈labels103 sq := by
  apply filtered_step (D:=1793381990400) (e:=1) (old:=labels102 sq) (by decide) (by decide) gate103 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate104 : Gate := ⟨139969,29736,139968⟩
def labels104 (sq : Bool) : List ℕ := if sq then [4,298896998396,597793996804,896690995196,896690995204,1195587993596,1494484992004,1793381990396] else [3,1793381990397]
private theorem step104 {n : ℕ} (sq : Bool) (prev : n%1793381990400∈labels103 sq)
    (allowed : gate104.admits sq n) : n%1793381990400∈labels104 sq := by
  apply filtered_step (D:=1793381990400) (e:=1) (old:=labels103 sq) (by decide) (by decide) gate104 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate105 : Gate := ⟨240571,192835,240570⟩
def labels105 (sq : Bool) : List ℕ := if sq then [4,896690995196,896690995204,1793381990396] else [3,1793381990397]
private theorem step105 {n : ℕ} (sq : Bool) (prev : n%1793381990400∈labels104 sq)
    (allowed : gate105.admits sq n) : n%1793381990400∈labels105 sq := by
  apply filtered_step (D:=1793381990400) (e:=1) (old:=labels104 sq) (by decide) (by decide) gate105 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate106 : Gate := ⟨52489,9768,13122⟩
def labels106 (sq : Bool) : List ℕ := if sq then [4,896690995204,1793381990396,2690072985596,2690072985604,3586763980804,4483454975996,5380145971196] else [3,1793381990397,1793381990403,3586763980797,3586763980803,5380145971197]
private theorem step106 {n : ℕ} (sq : Bool) (prev : n%1793381990400∈labels105 sq)
    (allowed : gate106.admits sq n) : n%5380145971200∈labels106 sq := by
  apply filtered_step (D:=1793381990400) (e:=3) (old:=labels105 sq) (by decide) (by decide) gate106 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate107 : Gate := ⟨183709,78157,13122⟩
def labels107 (sq : Bool) : List ℕ := if sq then [4,896690995204,1793381990396,2690072985596,2690072985604,3586763980804,4483454975996,5380145971196] else [3,1793381990403,3586763980797,5380145971197]
private theorem step107 {n : ℕ} (sq : Bool) (prev : n%5380145971200∈labels106 sq)
    (allowed : gate107.admits sq n) : n%5380145971200∈labels107 sq := by
  apply filtered_step (D:=5380145971200) (e:=1) (old:=labels106 sq) (by decide) (by decide) gate107 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates08 : List Gate := [gate096,gate097,gate098,gate099,gate100,gate101,gate102,gate103,gate104,gate105,gate106,gate107]

theorem part08 {n : ℕ} (sq : Bool) (prev : n%74724249600∈labels095 sq)
    (ok : ∀ g∈gates08,g.admits sq n) : n%5380145971200∈labels107 sq := by
  have u096 := step096 sq prev (ok gate096 (by decide +kernel))
  have u097 := step097 sq u096 (ok gate097 (by decide +kernel))
  have u098 := step098 sq u097 (ok gate098 (by decide +kernel))
  have u099 := step099 sq u098 (ok gate099 (by decide +kernel))
  have u100 := step100 sq u099 (ok gate100 (by decide +kernel))
  have u101 := step101 sq u100 (ok gate101 (by decide +kernel))
  have u102 := step102 sq u101 (ok gate102 (by decide +kernel))
  have u103 := step103 sq u102 (ok gate103 (by decide +kernel))
  have u104 := step104 sq u103 (ok gate104 (by decide +kernel))
  have u105 := step105 sq u104 (ok gate105 (by decide +kernel))
  have u106 := step106 sq u105 (ok gate106 (by decide +kernel))
  have u107 := step107 sq u106 (ok gate107 (by decide +kernel))
  exact u107

end A154258.AxisDoubling.Seed
