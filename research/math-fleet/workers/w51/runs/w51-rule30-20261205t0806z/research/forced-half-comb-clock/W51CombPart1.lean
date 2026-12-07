import W51CombTable

namespace W51.CanonicalComb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page256 : ∀ k : Fin 32, Checked record (256+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page288 : ∀ k : Fin 32, Checked record (288+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page320 : ∀ k : Fin 32, Checked record (320+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page352 : ∀ k : Fin 32, Checked record (352+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page384 : ∀ k : Fin 32, Checked record (384+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page416 : ∀ k : Fin 32, Checked record (416+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page448 : ∀ k : Fin 32, Checked record (448+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page480 : ∀ k : Fin 32, Checked record (480+k.val) := by decide +kernel

theorem part1 (i : Nat) (lo : 256≤i) (hi : i<512) : Checked record i := by
  by_cases h256 : i<288
  · have s := page256 ⟨i-256,by omega⟩
    simpa only [show 256+(i-256)=i by omega] using s
  by_cases h288 : i<320
  · have s := page288 ⟨i-288,by omega⟩
    simpa only [show 288+(i-288)=i by omega] using s
  by_cases h320 : i<352
  · have s := page320 ⟨i-320,by omega⟩
    simpa only [show 320+(i-320)=i by omega] using s
  by_cases h352 : i<384
  · have s := page352 ⟨i-352,by omega⟩
    simpa only [show 352+(i-352)=i by omega] using s
  by_cases h384 : i<416
  · have s := page384 ⟨i-384,by omega⟩
    simpa only [show 384+(i-384)=i by omega] using s
  by_cases h416 : i<448
  · have s := page416 ⟨i-416,by omega⟩
    simpa only [show 416+(i-416)=i by omega] using s
  by_cases h448 : i<480
  · have s := page448 ⟨i-448,by omega⟩
    simpa only [show 448+(i-448)=i by omega] using s
  by_cases h480 : i<512
  · have s := page480 ⟨i-480,by omega⟩
    simpa only [show 480+(i-480)=i by omega] using s
  omega

#print axioms part1
end W51.CanonicalComb
