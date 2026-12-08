import CertifiedAxisChunk06

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate084 : Gate := ⟨601,390,600⟩
def labels084 (sq : Bool) : List ℕ := if sq then [4,4151347196,4151347204,8302694396] else [3,1660538883,3321077757,3321077763,4981616637,4981616643,6642155517,8302694397]
private theorem step084 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels083 sq)
    (allowed : gate084.admits sq n) : n%8302694400∈labels084 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels083 sq) (by decide) (by decide) gate084 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate085 : Gate := ⟨701,589,700⟩
def labels085 (sq : Bool) : List ℕ := if sq then [4,4151347196,4151347204,8302694396] else [3,3321077757,3321077763,4981616637,4981616643,8302694397]
private theorem step085 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels084 sq)
    (allowed : gate085.admits sq n) : n%8302694400∈labels085 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels084 sq) (by decide) (by decide) gate085 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate086 : Gate := ⟨1051,711,1050⟩
def labels086 (sq : Bool) : List ℕ := if sq then [4,4151347196,4151347204,8302694396] else [3,3321077763,4981616637,8302694397]
private theorem step086 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels085 sq)
    (allowed : gate086.admits sq n) : n%8302694400∈labels086 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels085 sq) (by decide) (by decide) gate086 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate087 : Gate := ⟨1201,884,1200⟩
def labels087 (sq : Bool) : List ℕ := if sq then [4,4151347196,4151347204,8302694396] else [3,8302694397]
private theorem step087 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels086 sq)
    (allowed : gate087.admits sq n) : n%8302694400∈labels087 sq := by
  apply filtered_step (D:=8302694400) (e:=1) (old:=labels086 sq) (by decide) (by decide) gate087 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate088 : Gate := ⟨3889,2233,3888⟩
def labels088 (sq : Bool) : List ℕ := if sq then [4,4151347196,4151347204,8302694396,8302694404,12454041596,12454041604,16605388796,16605388804,20756735996,20756736004,24908083196] else [3,8302694403,16605388797,24908083197]
private theorem step088 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels087 sq)
    (allowed : gate088.admits sq n) : n%24908083200∈labels088 sq := by
  apply filtered_step (D:=8302694400) (e:=3) (old:=labels087 sq) (by decide) (by decide) gate088 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate089 : Gate := ⟨9721,8777,9720⟩
def labels089 (sq : Bool) : List ℕ := if sq then [4,4151347196,8302694404,12454041596,12454041604,16605388796,20756736004,24908083196] else [3,8302694403,16605388797,24908083197]
private theorem step089 {n : ℕ} (sq : Bool) (prev : n%24908083200∈labels088 sq)
    (allowed : gate089.admits sq n) : n%24908083200∈labels089 sq := by
  apply filtered_step (D:=24908083200) (e:=1) (old:=labels088 sq) (by decide) (by decide) gate089 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate090 : Gate := ⟨59779,45760,486⟩
def labels090 (sq : Bool) : List ℕ := if sq then [4,12454041596,12454041604,24908083196] else [3,8302694403,16605388797,24908083197]
private theorem step090 {n : ℕ} (sq : Bool) (prev : n%24908083200∈labels089 sq)
    (allowed : gate090.admits sq n) : n%24908083200∈labels090 sq := by
  apply filtered_step (D:=24908083200) (e:=1) (old:=labels089 sq) (by decide) (by decide) gate090 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate091 : Gate := ⟨72901,68020,12150⟩
def labels091 (sq : Bool) : List ℕ := if sq then [4,12454041596,12454041604,24908083196] else [3,24908083197]
private theorem step091 {n : ℕ} (sq : Bool) (prev : n%24908083200∈labels090 sq)
    (allowed : gate091.admits sq n) : n%24908083200∈labels091 sq := by
  apply filtered_step (D:=24908083200) (e:=1) (old:=labels090 sq) (by decide) (by decide) gate091 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate092 : Gate := ⟨1459,52,1458⟩
def labels092 (sq : Bool) : List ℕ := if sq then [4,12454041604,24908083196,37362124796,37362124804,49816166404,62270207996,74724249596] else [3,24908083197,24908083203,49816166397,49816166403,74724249597]
private theorem step092 {n : ℕ} (sq : Bool) (prev : n%24908083200∈labels091 sq)
    (allowed : gate092.admits sq n) : n%74724249600∈labels092 sq := by
  apply filtered_step (D:=24908083200) (e:=3) (old:=labels091 sq) (by decide) (by decide) gate092 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate093 : Gate := ⟨58321,36310,1458⟩
def labels093 (sq : Bool) : List ℕ := if sq then [4,37362124796,37362124804,74724249596] else [3,24908083197,24908083203,49816166397,49816166403,74724249597]
private theorem step093 {n : ℕ} (sq : Bool) (prev : n%74724249600∈labels092 sq)
    (allowed : gate093.admits sq n) : n%74724249600∈labels093 sq := by
  apply filtered_step (D:=74724249600) (e:=1) (old:=labels092 sq) (by decide) (by decide) gate093 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate094 : Gate := ⟨23327,13240,46656⟩
def labels094 (sq : Bool) : List ℕ := if sq then [4,37362124796,37362124804,74724249596] else [3,24908083197,49816166403,74724249597]
private theorem step094 {n : ℕ} (sq : Bool) (prev : n%74724249600∈labels093 sq)
    (allowed : gate094.admits sq n) : n%74724249600∈labels094 sq := by
  apply filtered_step (D:=74724249600) (e:=1) (old:=labels093 sq) (by decide) (by decide) gate094 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate095 : Gate := ⟨113723,25805,75816⟩
def labels095 (sq : Bool) : List ℕ := if sq then [4,37362124796,37362124804,74724249596] else [3,74724249597]
private theorem step095 {n : ℕ} (sq : Bool) (prev : n%74724249600∈labels094 sq)
    (allowed : gate095.admits sq n) : n%74724249600∈labels095 sq := by
  apply filtered_step (D:=74724249600) (e:=1) (old:=labels094 sq) (by decide) (by decide) gate095 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates07 : List Gate := [gate084,gate085,gate086,gate087,gate088,gate089,gate090,gate091,gate092,gate093,gate094,gate095]

theorem part07 {n : ℕ} (sq : Bool) (prev : n%8302694400∈labels083 sq)
    (ok : ∀ g∈gates07,g.admits sq n) : n%74724249600∈labels095 sq := by
  have u084 := step084 sq prev (ok gate084 (by decide +kernel))
  have u085 := step085 sq u084 (ok gate085 (by decide +kernel))
  have u086 := step086 sq u085 (ok gate086 (by decide +kernel))
  have u087 := step087 sq u086 (ok gate087 (by decide +kernel))
  have u088 := step088 sq u087 (ok gate088 (by decide +kernel))
  have u089 := step089 sq u088 (ok gate089 (by decide +kernel))
  have u090 := step090 sq u089 (ok gate090 (by decide +kernel))
  have u091 := step091 sq u090 (ok gate091 (by decide +kernel))
  have u092 := step092 sq u091 (ok gate092 (by decide +kernel))
  have u093 := step093 sq u092 (ok gate093 (by decide +kernel))
  have u094 := step094 sq u093 (ok gate094 (by decide +kernel))
  have u095 := step095 sq u094 (ok gate095 (by decide +kernel))
  exact u095

end A154258.AxisDoubling.Seed
