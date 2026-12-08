import CertifiedAxisChunk03

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate048 : Gate := ⟨90481,20727,104⟩
def labels048 (sq : Bool) : List ℕ := if sq then [4,83164,166324,415796,498956,498964,582116,582124,665284,914756,997916,1081076,1081084,1164244,1247404,1496876,1580036,1580044,1663196,1663204,1746364,1995836,2078996,2162156] else [3,166317,498957,498963,665283,831597,997923,1164237,1330563,1496877,1663197,1663203,1995843,2162157]
private theorem step048 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels047 sq)
    (allowed : gate048.admits sq n) : n%2162160∈labels048 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels047 sq) (by decide) (by decide) gate048 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate049 : Gate := ⟨131,25,130⟩
def labels049 (sq : Bool) : List ℕ := if sq then [4,83164,415796,498956,498964,582116,582124,665284,997916,1081076,1081084,1164244,1496876,1580036,1580044,1663196,1663204,1746364,2078996,2162156] else [3,166317,498957,498963,665283,831597,997923,1164237,1330563,1496877,1663197,1663203,1995843,2162157]
private theorem step049 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels048 sq)
    (allowed : gate049.admits sq n) : n%2162160∈labels049 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels048 sq) (by decide) (by decide) gate049 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate050 : Gate := ⟨467,172,936⟩
def labels050 (sq : Bool) : List ℕ := if sq then [4,83164,415796,498956,498964,582116,582124,665284,997916,1081076,1081084,1164244,1496876,1580036,1580044,1663196,1663204,1746364,2078996,2162156] else [3,498957,498963,665283,831597,997923,1164237,1330563,1496877,1663197,1663203,2162157]
private theorem step050 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels049 sq)
    (allowed : gate050.admits sq n) : n%2162160∈labels050 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels049 sq) (by decide) (by decide) gate050 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate051 : Gate := ⟨727,200,1456⟩
def labels051 (sq : Bool) : List ℕ := if sq then [4,83164,415796,498956,498964,582116,582124,665284,997916,1081076,1081084,1164244,1496876,1580036,1580044,1663196,1663204,1746364,2078996,2162156] else [3,498957,498963,665283,997923,1164237,1496877,1663197,1663203,2162157]
private theorem step051 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels050 sq)
    (allowed : gate051.admits sq n) : n%2162160∈labels051 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels050 sq) (by decide) (by decide) gate051 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate052 : Gate := ⟨857,564,1716⟩
def labels052 (sq : Bool) : List ℕ := if sq then [4,83164,498956,498964,582116,582124,997916,1081076,1081084,1164244,1580036,1580044,1663196,1663204,2078996,2162156] else [3,498957,498963,665283,997923,1164237,1496877,1663197,1663203,2162157]
private theorem step052 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels051 sq)
    (allowed : gate052.admits sq n) : n%2162160∈labels052 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels051 sq) (by decide) (by decide) gate052 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate053 : Gate := ⟨1171,67,1170⟩
def labels053 (sq : Bool) : List ℕ := if sq then [4,498956,498964,582116,582124,1081076,1081084,1580036,1580044,1663196,1663204,2162156] else [3,498957,498963,665283,997923,1164237,1496877,1663197,1663203,2162157]
private theorem step053 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels052 sq)
    (allowed : gate053.admits sq n) : n%2162160∈labels053 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels052 sq) (by decide) (by decide) gate053 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate054 : Gate := ⟨1249,45,624⟩
def labels054 (sq : Bool) : List ℕ := if sq then [4,498956,498964,582116,582124,1081076,1081084,1580036,1580044,1663196,1663204,2162156] else [3,498957,498963,997923,1164237,1663197,1663203,2162157]
private theorem step054 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels053 sq)
    (allowed : gate054.admits sq n) : n%2162160∈labels054 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels053 sq) (by decide) (by decide) gate054 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate055 : Gate := ⟨1637,686,3276⟩
def labels055 (sq : Bool) : List ℕ := if sq then [4,498956,582124,1081076,1081084,1580036,1663204,2162156] else [3,498957,498963,997923,1164237,1663197,1663203,2162157]
private theorem step055 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels054 sq)
    (allowed : gate055.admits sq n) : n%2162160∈labels055 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels054 sq) (by decide) (by decide) gate055 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate056 : Gate := ⟨1951,469,390⟩
def labels056 (sq : Bool) : List ℕ := if sq then [4,498956,582124,1081076,1081084,1580036,1663204,2162156] else [3,498957,997923,1164237,1663203,2162157]
private theorem step056 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels055 sq)
    (allowed : gate056.admits sq n) : n%2162160∈labels056 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels055 sq) (by decide) (by decide) gate056 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate057 : Gate := ⟨2081,252,130⟩
def labels057 (sq : Bool) : List ℕ := if sq then [4,1081076,1081084,2162156] else [3,498957,997923,1164237,1663203,2162157]
private theorem step057 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels056 sq)
    (allowed : gate057.admits sq n) : n%2162160∈labels057 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels056 sq) (by decide) (by decide) gate057 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate058 : Gate := ⟨2341,119,2340⟩
def labels058 (sq : Bool) : List ℕ := if sq then [4,1081076,1081084,2162156] else [3,997923,1164237,2162157]
private theorem step058 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels057 sq)
    (allowed : gate058.admits sq n) : n%2162160∈labels058 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels057 sq) (by decide) (by decide) gate058 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate059 : Gate := ⟨2731,776,390⟩
def labels059 (sq : Bool) : List ℕ := if sq then [4,1081076,1081084,2162156] else [3,2162157]
private theorem step059 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels058 sq)
    (allowed : gate059.admits sq n) : n%2162160∈labels059 sq := by
  apply filtered_step (D:=2162160) (e:=1) (old:=labels058 sq) (by decide) (by decide) gate059 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates04 : List Gate := [gate048,gate049,gate050,gate051,gate052,gate053,gate054,gate055,gate056,gate057,gate058,gate059]

theorem part04 {n : ℕ} (sq : Bool) (prev : n%2162160∈labels047 sq)
    (ok : ∀ g∈gates04,g.admits sq n) : n%2162160∈labels059 sq := by
  have u048 := step048 sq prev (ok gate048 (by decide +kernel))
  have u049 := step049 sq u048 (ok gate049 (by decide +kernel))
  have u050 := step050 sq u049 (ok gate050 (by decide +kernel))
  have u051 := step051 sq u050 (ok gate051 (by decide +kernel))
  have u052 := step052 sq u051 (ok gate052 (by decide +kernel))
  have u053 := step053 sq u052 (ok gate053 (by decide +kernel))
  have u054 := step054 sq u053 (ok gate054 (by decide +kernel))
  have u055 := step055 sq u054 (ok gate055 (by decide +kernel))
  have u056 := step056 sq u055 (ok gate056 (by decide +kernel))
  have u057 := step057 sq u056 (ok gate057 (by decide +kernel))
  have u058 := step058 sq u057 (ok gate058 (by decide +kernel))
  have u059 := step059 sq u058 (ok gate059 (by decide +kernel))
  exact u059

end A154258.AxisDoubling.Seed
