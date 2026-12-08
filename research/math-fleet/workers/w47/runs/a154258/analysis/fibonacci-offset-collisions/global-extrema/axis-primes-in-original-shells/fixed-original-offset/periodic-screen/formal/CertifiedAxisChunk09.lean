import CertifiedAxisChunk08

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate108 : Gate := ⟨183707,62552,367416⟩
def labels108 (sq : Bool) : List ℕ := if sq then [4,2690072985596,2690072985604,5380145971196] else [3,1793381990403,3586763980797,5380145971197]
private theorem step108 {n : ℕ} (sq : Bool) (prev : n%5380145971200∈labels107 sq)
    (allowed : gate108.admits sq n) : n%5380145971200∈labels108 sq := by
  apply filtered_step (D:=5380145971200) (e:=1) (old:=labels107 sq) (by decide) (by decide) gate108 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate109 : Gate := ⟨288683,110063,577368⟩
def labels109 (sq : Bool) : List ℕ := if sq then [4,2690072985596,2690072985604,5380145971196] else [3,5380145971197]
private theorem step109 {n : ℕ} (sq : Bool) (prev : n%5380145971200∈labels108 sq)
    (allowed : gate109.admits sq n) : n%5380145971200∈labels109 sq := by
  apply filtered_step (D:=5380145971200) (e:=1) (old:=labels108 sq) (by decide) (by decide) gate109 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate110 : Gate := ⟨251,169,250⟩
def labels110 (sq : Bool) : List ℕ := if sq then [4,2690072985596,2690072985604,5380145971196,5380145971204,8070218956796,8070218956804,10760291942396,10760291942404,13450364927996,13450364928004,16140437913596,16140437913604,18830510899196,18830510899204,21520583884796,21520583884804,24210656870396,24210656870404,26900729855996] else [3,5380145971203,10760291942397,10760291942403,16140437913597,16140437913603,21520583884797,26900729855997]
private theorem step110 {n : ℕ} (sq : Bool) (prev : n%5380145971200∈labels109 sq)
    (allowed : gate110.admits sq n) : n%26900729856000∈labels110 sq := by
  apply filtered_step (D:=5380145971200) (e:=5) (old:=labels109 sq) (by decide) (by decide) gate110 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate111 : Gate := ⟨751,86,750⟩
def labels111 (sq : Bool) : List ℕ := if sq then [4,2690072985596,2690072985604,5380145971204,8070218956796,10760291942396,10760291942404,13450364927996,13450364928004,16140437913596,16140437913604,18830510899204,21520583884796,24210656870396,24210656870404,26900729855996] else [3,5380145971203,10760291942397,10760291942403,16140437913597,16140437913603,21520583884797,26900729855997]
private theorem step111 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels110 sq)
    (allowed : gate111.admits sq n) : n%26900729856000∈labels111 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels110 sq) (by decide) (by decide) gate111 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate112 : Gate := ⟨2251,804,750⟩
def labels112 (sq : Bool) : List ℕ := if sq then [4,2690072985604,5380145971204,8070218956796,10760291942396,13450364927996,13450364928004,16140437913604,18830510899204,21520583884796,24210656870396,26900729855996] else [3,5380145971203,10760291942397,10760291942403,16140437913597,16140437913603,21520583884797,26900729855997]
private theorem step112 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels111 sq)
    (allowed : gate112.admits sq n) : n%26900729856000∈labels112 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels111 sq) (by decide) (by decide) gate112 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate113 : Gate := ⟨4001,1918,2000⟩
def labels113 (sq : Bool) : List ℕ := if sq then [4,2690072985604,5380145971204,8070218956796,10760291942396,13450364927996,13450364928004,16140437913604,18830510899204,21520583884796,24210656870396,26900729855996] else [3,5380145971203,10760291942397,16140437913603,21520583884797,26900729855997]
private theorem step113 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels112 sq)
    (allowed : gate113.admits sq n) : n%26900729856000∈labels113 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels112 sq) (by decide) (by decide) gate113 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate114 : Gate := ⟨5501,496,5500⟩
def labels114 (sq : Bool) : List ℕ := if sq then [4,2690072985604,5380145971204,8070218956796,10760291942396,13450364927996,13450364928004,16140437913604,18830510899204,21520583884796,24210656870396,26900729855996] else [3,10760291942397,16140437913603,26900729855997]
private theorem step114 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels113 sq)
    (allowed : gate114.admits sq n) : n%26900729856000∈labels114 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels113 sq) (by decide) (by decide) gate114 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate115 : Gate := ⟨665501,660034,5500⟩
def labels115 (sq : Bool) : List ℕ := if sq then [4,5380145971204,8070218956796,13450364927996,13450364928004,18830510899204,21520583884796,26900729855996] else [3,10760291942397,16140437913603,26900729855997]
private theorem step115 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels114 sq)
    (allowed : gate115.admits sq n) : n%26900729856000∈labels115 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels114 sq) (by decide) (by decide) gate115 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate116 : Gate := ⟨7001,4588,7000⟩
def labels116 (sq : Bool) : List ℕ := if sq then [4,13450364927996,13450364928004,26900729855996] else [3,10760291942397,16140437913603,26900729855997]
private theorem step116 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels115 sq)
    (allowed : gate116.admits sq n) : n%26900729856000∈labels116 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels115 sq) (by decide) (by decide) gate116 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate117 : Gate := ⟨9001,8192,1500⟩
def labels117 (sq : Bool) : List ℕ := if sq then [4,13450364927996,13450364928004,26900729855996] else [3,26900729855997]
private theorem step117 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels116 sq)
    (allowed : gate117.admits sq n) : n%26900729856000∈labels117 sq := by
  apply filtered_step (D:=26900729856000) (e:=1) (old:=labels116 sq) (by decide) (by decide) gate117 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate118 : Gate := ⟨97,3,196⟩
def labels118 (sq : Bool) : List ℕ := if sq then [4,13450364927996,26900729855996,26900729856004,40351094783996,40351094784004,53801459711996,53801459712004,67251824639996,67251824640004,80702189568004,94152554495996,94152554496004,107602919423996,121053284351996,121053284352004,134503649279996,134503649280004,147954014207996,147954014208004,161404379135996,161404379136004,174854744064004,188305108991996] else [3,26900729855997,26900729856003,53801459711997,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,134503649280003,161404379135997,161404379136003,188305108991997]
private theorem step118 {n : ℕ} (sq : Bool) (prev : n%26900729856000∈labels117 sq)
    (allowed : gate118.admits sq n) : n%188305108992000∈labels118 sq := by
  apply filtered_step (D:=26900729856000) (e:=7) (old:=labels117 sq) (by decide) (by decide) gate118 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate119 : Gate := ⟨293,198,588⟩
def labels119 (sq : Bool) : List ℕ := if sq then [4,13450364927996,26900729855996,26900729856004,40351094783996,40351094784004,53801459711996,53801459712004,67251824639996,67251824640004,80702189568004,94152554495996,94152554496004,107602919423996,121053284351996,121053284352004,134503649279996,134503649280004,147954014207996,147954014208004,161404379135996,161404379136004,174854744064004,188305108991996] else [3,26900729855997,26900729856003,53801459712003,80702189567997,80702189568003,107602919423997,107602919424003,134503649279997,161404379135997,161404379136003,188305108991997]
private theorem step119 {n : ℕ} (sq : Bool) (prev : n%188305108992000∈labels118 sq)
    (allowed : gate119.admits sq n) : n%188305108992000∈labels119 sq := by
  apply filtered_step (D:=188305108992000) (e:=1) (old:=labels118 sq) (by decide) (by decide) gate119 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates09 : List Gate := [gate108,gate109,gate110,gate111,gate112,gate113,gate114,gate115,gate116,gate117,gate118,gate119]

theorem part09 {n : ℕ} (sq : Bool) (prev : n%5380145971200∈labels107 sq)
    (ok : ∀ g∈gates09,g.admits sq n) : n%188305108992000∈labels119 sq := by
  have u108 := step108 sq prev (ok gate108 (by decide +kernel))
  have u109 := step109 sq u108 (ok gate109 (by decide +kernel))
  have u110 := step110 sq u109 (ok gate110 (by decide +kernel))
  have u111 := step111 sq u110 (ok gate111 (by decide +kernel))
  have u112 := step112 sq u111 (ok gate112 (by decide +kernel))
  have u113 := step113 sq u112 (ok gate113 (by decide +kernel))
  have u114 := step114 sq u113 (ok gate114 (by decide +kernel))
  have u115 := step115 sq u114 (ok gate115 (by decide +kernel))
  have u116 := step116 sq u115 (ok gate116 (by decide +kernel))
  have u117 := step117 sq u116 (ok gate117 (by decide +kernel))
  have u118 := step118 sq u117 (ok gate118 (by decide +kernel))
  have u119 := step119 sq u118 (ok gate119 (by decide +kernel))
  exact u119

end A154258.AxisDoubling.Seed
