import CertifiedAxisChunk04

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate060 : Gate := ⟨1103,643,96⟩
def labels060 (sq : Bool) : List ℕ := if sq then [4,2162156,2162164,4324316] else [3,2162157,2162163,4324317]
private theorem step060 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels059 sq)
    (allowed : gate060.admits sq n) : n%4324320∈labels060 sq := by
  apply filtered_step (D:=2162160) (e:=2) (old:=labels059 sq) (by decide) (by decide) gate060 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate061 : Gate := ⟨1601,1597,160⟩
def labels061 (sq : Bool) : List ℕ := if sq then [4,2162156,2162164,4324316] else [3,4324317]
private theorem step061 {n : ℕ} (sq : Bool) (prev : n%4324320∈labels060 sq)
    (allowed : gate061.admits sq n) : n%4324320∈labels061 sq := by
  apply filtered_step (D:=4324320) (e:=1) (old:=labels060 sq) (by decide) (by decide) gate061 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate062 : Gate := ⟨223,115,448⟩
def labels062 (sq : Bool) : List ℕ := if sq then [4,4324316,4324324,8648636] else [3,4324317,4324323,8648637]
private theorem step062 {n : ℕ} (sq : Bool) (prev : n%4324320∈labels061 sq)
    (allowed : gate062.admits sq n) : n%8648640∈labels062 sq := by
  apply filtered_step (D:=4324320) (e:=2) (old:=labels061 sq) (by decide) (by decide) gate062 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate063 : Gate := ⟨449,445,448⟩
def labels063 (sq : Bool) : List ℕ := if sq then [4,4324316,4324324,8648636] else [3,8648637]
private theorem step063 {n : ℕ} (sq : Bool) (prev : n%8648640∈labels062 sq)
    (allowed : gate063.admits sq n) : n%8648640∈labels063 sq := by
  apply filtered_step (D:=8648640) (e:=1) (old:=labels062 sq) (by decide) (by decide) gate063 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate064 : Gate := ⟨641,637,640⟩
def labels064 (sq : Bool) : List ℕ := if sq then [4,4324316,4324324,8648636,8648644,12972956,12972964,17297276] else [3,17297277]
private theorem step064 {n : ℕ} (sq : Bool) (prev : n%8648640∈labels063 sq)
    (allowed : gate064.admits sq n) : n%17297280∈labels064 sq := by
  apply filtered_step (D:=8648640) (e:=2) (old:=labels063 sq) (by decide) (by decide) gate064 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate065 : Gate := ⟨4481,3566,128⟩
def labels065 (sq : Bool) : List ℕ := if sq then [4,8648636,8648644,17297276] else [3,17297277]
private theorem step065 {n : ℕ} (sq : Bool) (prev : n%17297280∈labels064 sq)
    (allowed : gate065.admits sq n) : n%17297280∈labels065 sq := by
  apply filtered_step (D:=17297280) (e:=1) (old:=labels064 sq) (by decide) (by decide) gate065 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate066 : Gate := ⟨127,32,256⟩
def labels066 (sq : Bool) : List ℕ := if sq then [4,17297276,17297284,34594556] else [3,17297277,17297283,34594557]
private theorem step066 {n : ℕ} (sq : Bool) (prev : n%17297280∈labels065 sq)
    (allowed : gate066.admits sq n) : n%34594560∈labels066 sq := by
  apply filtered_step (D:=17297280) (e:=2) (old:=labels065 sq) (by decide) (by decide) gate066 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate067 : Gate := ⟨14081,14077,14080⟩
def labels067 (sq : Bool) : List ℕ := if sq then [4,17297276,17297284,34594556] else [3,34594557]
private theorem step067 {n : ℕ} (sq : Bool) (prev : n%34594560∈labels066 sq)
    (allowed : gate067.admits sq n) : n%34594560∈labels067 sq := by
  apply filtered_step (D:=34594560) (e:=1) (old:=labels066 sq) (by decide) (by decide) gate067 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate068 : Gate := ⟨7681,7677,7680⟩
def labels068 (sq : Bool) : List ℕ := if sq then [4,17297276,17297284,34594556,34594564,51891836,51891844,69189116] else [3,69189117]
private theorem step068 {n : ℕ} (sq : Bool) (prev : n%34594560∈labels067 sq)
    (allowed : gate068.admits sq n) : n%69189120∈labels068 sq := by
  apply filtered_step (D:=34594560) (e:=2) (old:=labels067 sq) (by decide) (by decide) gate068 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate069 : Gate := ⟨25343,15187,50688⟩
def labels069 (sq : Bool) : List ℕ := if sq then [4,34594556,34594564,69189116] else [3,69189117]
private theorem step069 {n : ℕ} (sq : Bool) (prev : n%69189120∈labels068 sq)
    (allowed : gate069.admits sq n) : n%69189120∈labels069 sq := by
  apply filtered_step (D:=69189120) (e:=1) (old:=labels068 sq) (by decide) (by decide) gate069 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate070 : Gate := ⟨3583,2131,7168⟩
def labels070 (sq : Bool) : List ℕ := if sq then [4,69189116,69189124,138378236] else [3,69189117,69189123,138378237]
private theorem step070 {n : ℕ} (sq : Bool) (prev : n%69189120∈labels069 sq)
    (allowed : gate070.admits sq n) : n%138378240∈labels070 sq := by
  apply filtered_step (D:=69189120) (e:=2) (old:=labels069 sq) (by decide) (by decide) gate070 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate071 : Gate := ⟨138241,138237,9216⟩
def labels071 (sq : Bool) : List ℕ := if sq then [4,69189116,69189124,138378236] else [3,138378237]
private theorem step071 {n : ℕ} (sq : Bool) (prev : n%138378240∈labels070 sq)
    (allowed : gate071.admits sq n) : n%138378240∈labels071 sq := by
  apply filtered_step (D:=138378240) (e:=1) (old:=labels070 sq) (by decide) (by decide) gate071 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates05 : List Gate := [gate060,gate061,gate062,gate063,gate064,gate065,gate066,gate067,gate068,gate069,gate070,gate071]

theorem part05 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels059 sq)
    (ok : ∀ g∈gates05,g.admits sq n) : n%138378240∈labels071 sq := by
  have u060 := step060 sq prev (ok gate060 (by decide +kernel))
  have u061 := step061 sq u060 (ok gate061 (by decide +kernel))
  have u062 := step062 sq u061 (ok gate062 (by decide +kernel))
  have u063 := step063 sq u062 (ok gate063 (by decide +kernel))
  have u064 := step064 sq u063 (ok gate064 (by decide +kernel))
  have u065 := step065 sq u064 (ok gate065 (by decide +kernel))
  have u066 := step066 sq u065 (ok gate066 (by decide +kernel))
  have u067 := step067 sq u066 (ok gate067 (by decide +kernel))
  have u068 := step068 sq u067 (ok gate068 (by decide +kernel))
  have u069 := step069 sq u068 (ok gate069 (by decide +kernel))
  have u070 := step070 sq u069 (ok gate070 (by decide +kernel))
  have u071 := step071 sq u070 (ok gate071 (by decide +kernel))
  exact u071

end A154258.AxisDoubling.Seed
