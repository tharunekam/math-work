import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_0 : ∀ k : Fin 32, Checked collarTable (0+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_32 : ∀ k : Fin 32, Checked collarTable (32+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_64 : ∀ k : Fin 32, Checked collarTable (64+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_96 : ∀ k : Fin 32, Checked collarTable (96+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_128 : ∀ k : Fin 32, Checked collarTable (128+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_160 : ∀ k : Fin 32, Checked collarTable (160+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_192 : ∀ k : Fin 32, Checked collarTable (192+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_224 : ∀ k : Fin 32, Checked collarTable (224+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_256 : ∀ k : Fin 32, Checked collarTable (256+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_288 : ∀ k : Fin 32, Checked collarTable (288+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_320 : ∀ k : Fin 32, Checked collarTable (320+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_352 : ∀ k : Fin 32, Checked collarTable (352+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_384 : ∀ k : Fin 32, Checked collarTable (384+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_416 : ∀ k : Fin 32, Checked collarTable (416+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_448 : ∀ k : Fin 32, Checked collarTable (448+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_480 : ∀ k : Fin 32, Checked collarTable (480+k.val) := by
  decide +kernel

theorem block00 (i : Nat) (lo : 0 ≤ i) (hi : i < 512) :
    Checked collarTable i := by
  by_cases h0 : i < 32
  · have p := page_0 ⟨i-0, by omega⟩
    simpa only [show 0+(i-0)=i by omega] using p
  by_cases h32 : i < 64
  · have p := page_32 ⟨i-32, by omega⟩
    simpa only [show 32+(i-32)=i by omega] using p
  by_cases h64 : i < 96
  · have p := page_64 ⟨i-64, by omega⟩
    simpa only [show 64+(i-64)=i by omega] using p
  by_cases h96 : i < 128
  · have p := page_96 ⟨i-96, by omega⟩
    simpa only [show 96+(i-96)=i by omega] using p
  by_cases h128 : i < 160
  · have p := page_128 ⟨i-128, by omega⟩
    simpa only [show 128+(i-128)=i by omega] using p
  by_cases h160 : i < 192
  · have p := page_160 ⟨i-160, by omega⟩
    simpa only [show 160+(i-160)=i by omega] using p
  by_cases h192 : i < 224
  · have p := page_192 ⟨i-192, by omega⟩
    simpa only [show 192+(i-192)=i by omega] using p
  by_cases h224 : i < 256
  · have p := page_224 ⟨i-224, by omega⟩
    simpa only [show 224+(i-224)=i by omega] using p
  by_cases h256 : i < 288
  · have p := page_256 ⟨i-256, by omega⟩
    simpa only [show 256+(i-256)=i by omega] using p
  by_cases h288 : i < 320
  · have p := page_288 ⟨i-288, by omega⟩
    simpa only [show 288+(i-288)=i by omega] using p
  by_cases h320 : i < 352
  · have p := page_320 ⟨i-320, by omega⟩
    simpa only [show 320+(i-320)=i by omega] using p
  by_cases h352 : i < 384
  · have p := page_352 ⟨i-352, by omega⟩
    simpa only [show 352+(i-352)=i by omega] using p
  by_cases h384 : i < 416
  · have p := page_384 ⟨i-384, by omega⟩
    simpa only [show 384+(i-384)=i by omega] using p
  by_cases h416 : i < 448
  · have p := page_416 ⟨i-416, by omega⟩
    simpa only [show 416+(i-416)=i by omega] using p
  by_cases h448 : i < 480
  · have p := page_448 ⟨i-448, by omega⟩
    simpa only [show 448+(i-448)=i by omega] using p
  by_cases h480 : i < 512
  · have p := page_480 ⟨i-480, by omega⟩
    simpa only [show 480+(i-480)=i by omega] using p
  omega

#print axioms block00

end W51.RightCollar
