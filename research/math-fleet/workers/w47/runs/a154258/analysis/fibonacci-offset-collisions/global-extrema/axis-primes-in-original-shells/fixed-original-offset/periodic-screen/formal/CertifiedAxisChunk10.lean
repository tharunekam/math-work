import SeedBoundaries

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate120 : Gate := ⟨3529,2054,588⟩
def labels120 (sq : Bool) : List ℕ := if sq then [4,13450364927996,26900729855996,26900729856004,40351094783996,40351094784004,53801459711996,53801459712004,67251824639996,67251824640004,80702189568004,94152554495996,94152554496004,107602919423996,121053284351996,121053284352004,134503649279996,134503649280004,147954014207996,147954014208004,161404379135996,161404379136004,174854744064004,188305108991996] else [3,26900729856003,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,161404379135997,188305108991997]
private theorem step120 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels119 sq)
    (allowed : gate120.admits sq n) : n%188305108992000∈labels120 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels119 sq) (by decide) (by decide) gate120 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate121 : Gate := ⟨491,263,490⟩
def labels121 (sq : Bool) : List ℕ := if sq then [4,26900729855996,26900729856004,40351094783996,40351094784004,53801459711996,53801459712004,67251824639996,67251824640004,94152554495996,94152554496004,121053284351996,121053284352004,134503649279996,134503649280004,147954014207996,147954014208004,161404379135996,161404379136004,188305108991996] else [3,26900729856003,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,161404379135997,188305108991997]
private theorem step121 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels120 sq)
    (allowed : gate121.admits sq n) : n%188305108992000∈labels121 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels120 sq) (by decide) (by decide) gate121 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate122 : Gate := ⟨1471,539,490⟩
def labels122 (sq : Bool) : List ℕ := if sq then [4,26900729855996,26900729856004,40351094783996,40351094784004,53801459711996,53801459712004,67251824639996,67251824640004,94152554495996,94152554496004,121053284351996,121053284352004,134503649279996,134503649280004,147954014207996,147954014208004,161404379135996,161404379136004,188305108991996] else [3,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,188305108991997]
private theorem step122 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels121 sq)
    (allowed : gate122.admits sq n) : n%188305108992000∈labels122 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels121 sq) (by decide) (by decide) gate122 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate123 : Gate := ⟨587,160,1176⟩
def labels123 (sq : Bool) : List ℕ := if sq then [4,26900729855996,26900729856004,40351094783996,53801459712004,67251824639996,67251824640004,94152554495996,94152554496004,121053284351996,121053284352004,134503649279996,147954014208004,161404379135996,161404379136004,188305108991996] else [3,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,188305108991997]
private theorem step123 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels122 sq)
    (allowed : gate123.admits sq n) : n%188305108992000∈labels123 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels122 sq) (by decide) (by decide) gate123 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate124 : Gate := ⟨1567,204,3136⟩
def labels124 (sq : Bool) : List ℕ := if sq then [4,26900729856004,40351094783996,53801459712004,67251824639996,94152554495996,94152554496004,121053284352004,134503649279996,147954014208004,161404379135996,188305108991996] else [3,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,188305108991997]
private theorem step124 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels123 sq)
    (allowed : gate124.admits sq n) : n%188305108992000∈labels124 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels123 sq) (by decide) (by decide) gate124 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate125 : Gate := ⟨4703,3314,3136⟩
def labels125 (sq : Bool) : List ℕ := if sq then [4,26900729856004,40351094783996,53801459712004,67251824639996,94152554495996,94152554496004,121053284352004,134503649279996,147954014208004,161404379135996,188305108991996] else [3,80702189567997,80702189568003,107602919423997,107602919424003,188305108991997]
private theorem step125 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels124 sq)
    (allowed : gate125.admits sq n) : n%188305108992000∈labels125 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels124 sq) (by decide) (by decide) gate125 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate126 : Gate := ⟨2549,175,2548⟩
def labels126 (sq : Bool) : List ℕ := if sq then [4,40351094783996,53801459712004,94152554495996,94152554496004,134503649279996,147954014208004,188305108991996] else [3,80702189567997,80702189568003,107602919423997,107602919424003,188305108991997]
private theorem step126 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels125 sq)
    (allowed : gate126.admits sq n) : n%188305108992000∈labels126 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels125 sq) (by decide) (by decide) gate126 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate127 : Gate := ⟨3527,867,7056⟩
def labels127 (sq : Bool) : List ℕ := if sq then [4,40351094783996,53801459712004,94152554495996,94152554496004,134503649279996,147954014208004,188305108991996] else [3,80702189568003,107602919423997,188305108991997]
private theorem step127 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels126 sq)
    (allowed : gate127.admits sq n) : n%188305108992000∈labels127 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels126 sq) (by decide) (by decide) gate127 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate128 : Gate := ⟨1291249,1117031,7056⟩
def labels128 (sq : Bool) : List ℕ := if sq then [4,40351094783996,53801459712004,94152554495996,94152554496004,134503649279996,147954014208004,188305108991996] else [3,188305108991997]
private theorem step128 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels127 sq)
    (allowed : gate128.admits sq n) : n%188305108992000∈labels128 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels127 sq) (by decide) (by decide) gate128 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate129 : Gate := ⟨5881,2574,392⟩
def labels129 (sq : Bool) : List ℕ := if sq then [4,94152554495996,94152554496004,188305108991996] else [3,188305108991997]
private theorem step129 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels128 sq)
    (allowed : gate129.admits sq n) : n%188305108992000∈labels129 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels128 sq) (by decide) (by decide) gate129 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate130 : Gate := ⟨11251,7727,11250⟩
def labels130 (sq : Bool) : List ℕ := if sq then [4,94152554495996,94152554496004,188305108991996,188305108992004,282457663487996,282457663488004,376610217983996,376610217984004,470762772479996,470762772480004,564915326975996,564915326976004,659067881471996,659067881472004,753220435967996,753220435968004,847372990463996,847372990464004,941525544959996] else [3,188305108992003,376610217983997,376610217984003,564915326975997,564915326976003,753220435967997,941525544959997]
private theorem step130 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels129 sq)
    (allowed : gate130.admits sq n) : n%941525544960000∈labels130 sq := by
  apply filtered_step (D:=188305108992000) (e:=5) (old:=labels129 sq) (by decide) (by decide) gate130 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate131 : Gate := ⟨22501,11659,11250⟩
private theorem step131 {n : ℕ} (sq : Bool) (prev : n%941525544960000∈labels130 sq)
    (allowed : gate131.admits sq n) : n%941525544960000∈labels131 sq := by
  apply filtered_step (D:=941525544960000) (e:=1) (old:=labels130 sq) (by decide) (by decide) gate131 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates10 : List Gate := [gate120,gate121,gate122,gate123,gate124,gate125,gate126,gate127,gate128,gate129,gate130,gate131]

theorem part10 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels119 sq)
    (ok : ∀ g∈gates10,g.admits sq n) : n%941525544960000∈labels131 sq := by
  have u120 := step120 sq prev (ok gate120 (by decide +kernel))
  have u121 := step121 sq u120 (ok gate121 (by decide +kernel))
  have u122 := step122 sq u121 (ok gate122 (by decide +kernel))
  have u123 := step123 sq u122 (ok gate123 (by decide +kernel))
  have u124 := step124 sq u123 (ok gate124 (by decide +kernel))
  have u125 := step125 sq u124 (ok gate125 (by decide +kernel))
  have u126 := step126 sq u125 (ok gate126 (by decide +kernel))
  have u127 := step127 sq u126 (ok gate127 (by decide +kernel))
  have u128 := step128 sq u127 (ok gate128 (by decide +kernel))
  have u129 := step129 sq u128 (ok gate129 (by decide +kernel))
  have u130 := step130 sq u129 (ok gate130 (by decide +kernel))
  have u131 := step131 sq u130 (ok gate131 (by decide +kernel))
  exact u131

end A154258.AxisDoubling.Seed
