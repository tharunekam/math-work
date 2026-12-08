import CertifiedAxisChunk05

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate072 : Gate := ⟨12289,12285,6144⟩
def labels072 (sq : Bool) : List ℕ := if sq then [4,69189116,69189124,138378236,138378244,207567356,207567364,276756476] else [3,276756477]
private theorem step072 {n : ℕ} (sq : Bool) (prev : n%138378240∈labels071 sq)
    (allowed : gate072.admits sq n) : n%276756480∈labels072 sq := by
  apply filtered_step (D:=138378240) (e:=2) (old:=labels071 sq) (by decide) (by decide) gate072 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate073 : Gate := ⟨27647,11040,55296⟩
def labels073 (sq : Bool) : List ℕ := if sq then [4,138378236,138378244,276756476] else [3,276756477]
private theorem step073 {n : ℕ} (sq : Bool) (prev : n%276756480∈labels072 sq)
    (allowed : gate073.admits sq n) : n%276756480∈labels073 sq := by
  apply filtered_step (D:=276756480) (e:=1) (old:=labels072 sq) (by decide) (by decide) gate073 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate074 : Gate := ⟨6143,3667,12288⟩
def labels074 (sq : Bool) : List ℕ := if sq then [4,276756476,276756484,553512956] else [3,276756477,276756483,553512957]
private theorem step074 {n : ℕ} (sq : Bool) (prev : n%276756480∈labels073 sq)
    (allowed : gate074.admits sq n) : n%553512960∈labels074 sq := by
  apply filtered_step (D:=276756480) (e:=2) (old:=labels073 sq) (by decide) (by decide) gate074 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate075 : Gate := ⟨61441,61437,61440⟩
def labels075 (sq : Bool) : List ℕ := if sq then [4,276756476,276756484,553512956] else [3,553512957]
private theorem step075 {n : ℕ} (sq : Bool) (prev : n%553512960∈labels074 sq)
    (allowed : gate075.admits sq n) : n%553512960∈labels075 sq := by
  apply filtered_step (D:=553512960) (e:=1) (old:=labels074 sq) (by decide) (by decide) gate075 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate076 : Gate := ⟨647,165,1296⟩
def labels076 (sq : Bool) : List ℕ := if sq then [4,276756484,553512956,830269436,830269444,1107025924,1383782396,1660538876] else [3,553512957,553512963,1107025917,1107025923,1660538877]
private theorem step076 {n : ℕ} (sq : Bool) (prev : n%553512960∈labels075 sq)
    (allowed : gate076.admits sq n) : n%1660538880∈labels076 sq := by
  apply filtered_step (D:=553512960) (e:=3) (old:=labels075 sq) (by decide) (by decide) gate076 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate077 : Gate := ⟨1621,581,810⟩
def labels077 (sq : Bool) : List ℕ := if sq then [4,276756484,553512956,830269436,830269444,1107025924,1383782396,1660538876] else [3,553512963,1107025917,1660538877]
private theorem step077 {n : ℕ} (sq : Bool) (prev : n%1660538880∈labels076 sq)
    (allowed : gate077.admits sq n) : n%1660538880∈labels077 sq := by
  apply filtered_step (D:=1660538880) (e:=1) (old:=labels076 sq) (by decide) (by decide) gate077 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate078 : Gate := ⟨4861,4766,810⟩
def labels078 (sq : Bool) : List ℕ := if sq then [4,830269436,830269444,1660538876] else [3,553512963,1107025917,1660538877]
private theorem step078 {n : ℕ} (sq : Bool) (prev : n%1660538880∈labels077 sq)
    (allowed : gate078.admits sq n) : n%1660538880∈labels078 sq := by
  apply filtered_step (D:=1660538880) (e:=1) (old:=labels077 sq) (by decide) (by decide) gate078 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate079 : Gate := ⟨33211,14362,810⟩
def labels079 (sq : Bool) : List ℕ := if sq then [4,830269436,830269444,1660538876] else [3,1660538877]
private theorem step079 {n : ℕ} (sq : Bool) (prev : n%1660538880∈labels078 sq)
    (allowed : gate079.admits sq n) : n%1660538880∈labels079 sq := by
  apply filtered_step (D:=1660538880) (e:=1) (old:=labels078 sq) (by decide) (by decide) gate079 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate080 : Gate := ⟨101,13,50⟩
def labels080 (sq : Bool) : List ℕ := if sq then [4,830269444,1660538876,1660538884,2490808316,2490808324,3321077756,4151347196,4151347204,4981616644,5811886076,5811886084,6642155516,6642155524,7472424956,8302694396] else [3,1660538877,1660538883,3321077757,3321077763,4981616637,4981616643,6642155517,6642155523,8302694397]
private theorem step080 {n : ℕ} (sq : Bool) (prev : n%1660538880∈labels079 sq)
    (allowed : gate080.admits sq n) : n%8302694400∈labels080 sq := by
  apply filtered_step (D:=1660538880) (e:=5) (old:=labels079 sq) (by decide) (by decide) gate080 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate081 : Gate := ⟨151,116,50⟩
def labels081 (sq : Bool) : List ℕ := if sq then [4,830269444,1660538876,1660538884,2490808316,2490808324,3321077756,4151347196,4151347204,4981616644,5811886076,5811886084,6642155516,6642155524,7472424956,8302694396] else [3,1660538883,3321077757,3321077763,4981616637,4981616643,6642155517,8302694397]
private theorem step081 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels080 sq)
    (allowed : gate081.admits sq n) : n%8302694400∈labels081 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels080 sq) (by decide) (by decide) gate081 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate082 : Gate := ⟨401,247,200⟩
def labels082 (sq : Bool) : List ℕ := if sq then [4,1660538876,1660538884,2490808316,2490808324,4151347196,4151347204,5811886076,5811886084,6642155516,6642155524,8302694396] else [3,1660538883,3321077757,3321077763,4981616637,4981616643,6642155517,8302694397]
private theorem step082 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels081 sq)
    (allowed : gate082.admits sq n) : n%8302694400∈labels082 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels081 sq) (by decide) (by decide) gate082 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate083 : Gate := ⟨570601,403559,200⟩
def labels083 (sq : Bool) : List ℕ := if sq then [4,1660538876,2490808324,4151347196,4151347204,5811886076,6642155524,8302694396] else [3,1660538883,3321077757,3321077763,4981616637,4981616643,6642155517,8302694397]
private theorem step083 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels082 sq)
    (allowed : gate083.admits sq n) : n%8302694400∈labels083 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels082 sq) (by decide) (by decide) gate083 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates06 : List Gate := [gate072,gate073,gate074,gate075,gate076,gate077,gate078,gate079,gate080,gate081,gate082,gate083]

theorem part06 {n : ℕ} (sq : Bool) (prev : n%138378240∈labels071 sq)
    (ok : ∀ g∈gates06,g.admits sq n) : n%8302694400∈labels083 sq := by
  have u072 := step072 sq prev (ok gate072 (by decide +kernel))
  have u073 := step073 sq u072 (ok gate073 (by decide +kernel))
  have u074 := step074 sq u073 (ok gate074 (by decide +kernel))
  have u075 := step075 sq u074 (ok gate075 (by decide +kernel))
  have u076 := step076 sq u075 (ok gate076 (by decide +kernel))
  have u077 := step077 sq u076 (ok gate077 (by decide +kernel))
  have u078 := step078 sq u077 (ok gate078 (by decide +kernel))
  have u079 := step079 sq u078 (ok gate079 (by decide +kernel))
  have u080 := step080 sq u079 (ok gate080 (by decide +kernel))
  have u081 := step081 sq u080 (ok gate081 (by decide +kernel))
  have u082 := step082 sq u081 (ok gate082 (by decide +kernel))
  have u083 := step083 sq u082 (ok gate083 (by decide +kernel))
  exact u083

end A154258.AxisDoubling.Seed
