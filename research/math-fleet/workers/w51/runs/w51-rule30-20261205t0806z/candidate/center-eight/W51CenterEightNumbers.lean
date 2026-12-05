import W51CenterEightData

/-! Each page replays actual singleton samples at the recorded center witnesses. -/

namespace W51.CenterEight.Numbers
open W51.CenterEight.Data

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked0 : Page 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked1 : Page 1 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked2 : Page 2 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked3 : Page 3 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked4 : Page 4 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked5 : Page 5 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked6 : Page 6 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked7 : Page 7 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked8 : Page 8 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked9 : Page 9 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked10 : Page 10 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked11 : Page 11 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked12 : Page 12 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked13 : Page 13 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked14 : Page 14 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 140000000 in
private theorem checked15 : Page 15 := by decide +kernel

private theorem pages : ∀ q : Nat, q<16 → Page q
  | 0,_ => checked0
  | 1,_ => checked1
  | 2,_ => checked2
  | 3,_ => checked3
  | 4,_ => checked4
  | 5,_ => checked5
  | 6,_ => checked6
  | 7,_ => checked7
  | 8,_ => checked8
  | 9,_ => checked9
  | 10,_ => checked10
  | 11,_ => checked11
  | 12,_ => checked12
  | 13,_ => checked13
  | 14,_ => checked14
  | 15,_ => checked15
  | q+16,h => by omega

theorem witness (w : Nat) (hw : w<256) (z : Bool) (ok : allowed w z=true) : Good w z := by
  have data := pages (w/16) (by omega) ⟨w%16,by omega⟩ z
  change allowed (16*(w/16)+w%16) z=true → Good (16*(w/16)+w%16) z at data
  rw [show 16*(w/16)+w%16=w by omega] at data
  exact data ok

#print axioms witness
end W51.CenterEight.Numbers
