import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4096 : ∀ k : Fin 32, Checked collarTable (4096+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4128 : ∀ k : Fin 32, Checked collarTable (4128+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4160 : ∀ k : Fin 32, Checked collarTable (4160+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4192 : ∀ k : Fin 32, Checked collarTable (4192+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4224 : ∀ k : Fin 32, Checked collarTable (4224+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4256 : ∀ k : Fin 32, Checked collarTable (4256+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4288 : ∀ k : Fin 32, Checked collarTable (4288+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4320 : ∀ k : Fin 32, Checked collarTable (4320+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4352 : ∀ k : Fin 32, Checked collarTable (4352+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4384 : ∀ k : Fin 32, Checked collarTable (4384+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4416 : ∀ k : Fin 32, Checked collarTable (4416+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4448 : ∀ k : Fin 32, Checked collarTable (4448+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4480 : ∀ k : Fin 32, Checked collarTable (4480+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4512 : ∀ k : Fin 32, Checked collarTable (4512+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4544 : ∀ k : Fin 32, Checked collarTable (4544+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4576 : ∀ k : Fin 32, Checked collarTable (4576+k.val) := by
  decide +kernel

theorem block08 (i : Nat) (lo : 4096 ≤ i) (hi : i < 4608) :
    Checked collarTable i := by
  by_cases h4096 : i < 4128
  · have p := page_4096 ⟨i-4096, by omega⟩
    simpa only [show 4096+(i-4096)=i by omega] using p
  by_cases h4128 : i < 4160
  · have p := page_4128 ⟨i-4128, by omega⟩
    simpa only [show 4128+(i-4128)=i by omega] using p
  by_cases h4160 : i < 4192
  · have p := page_4160 ⟨i-4160, by omega⟩
    simpa only [show 4160+(i-4160)=i by omega] using p
  by_cases h4192 : i < 4224
  · have p := page_4192 ⟨i-4192, by omega⟩
    simpa only [show 4192+(i-4192)=i by omega] using p
  by_cases h4224 : i < 4256
  · have p := page_4224 ⟨i-4224, by omega⟩
    simpa only [show 4224+(i-4224)=i by omega] using p
  by_cases h4256 : i < 4288
  · have p := page_4256 ⟨i-4256, by omega⟩
    simpa only [show 4256+(i-4256)=i by omega] using p
  by_cases h4288 : i < 4320
  · have p := page_4288 ⟨i-4288, by omega⟩
    simpa only [show 4288+(i-4288)=i by omega] using p
  by_cases h4320 : i < 4352
  · have p := page_4320 ⟨i-4320, by omega⟩
    simpa only [show 4320+(i-4320)=i by omega] using p
  by_cases h4352 : i < 4384
  · have p := page_4352 ⟨i-4352, by omega⟩
    simpa only [show 4352+(i-4352)=i by omega] using p
  by_cases h4384 : i < 4416
  · have p := page_4384 ⟨i-4384, by omega⟩
    simpa only [show 4384+(i-4384)=i by omega] using p
  by_cases h4416 : i < 4448
  · have p := page_4416 ⟨i-4416, by omega⟩
    simpa only [show 4416+(i-4416)=i by omega] using p
  by_cases h4448 : i < 4480
  · have p := page_4448 ⟨i-4448, by omega⟩
    simpa only [show 4448+(i-4448)=i by omega] using p
  by_cases h4480 : i < 4512
  · have p := page_4480 ⟨i-4480, by omega⟩
    simpa only [show 4480+(i-4480)=i by omega] using p
  by_cases h4512 : i < 4544
  · have p := page_4512 ⟨i-4512, by omega⟩
    simpa only [show 4512+(i-4512)=i by omega] using p
  by_cases h4544 : i < 4576
  · have p := page_4544 ⟨i-4544, by omega⟩
    simpa only [show 4544+(i-4544)=i by omega] using p
  by_cases h4576 : i < 4608
  · have p := page_4576 ⟨i-4576, by omega⟩
    simpa only [show 4576+(i-4576)=i by omega] using p
  omega

#print axioms block08

end W51.RightCollar
