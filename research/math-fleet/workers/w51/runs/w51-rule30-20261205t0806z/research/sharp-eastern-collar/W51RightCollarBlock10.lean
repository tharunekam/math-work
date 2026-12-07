import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5120 : ∀ k : Fin 32, Checked collarTable (5120+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5152 : ∀ k : Fin 32, Checked collarTable (5152+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5184 : ∀ k : Fin 32, Checked collarTable (5184+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5216 : ∀ k : Fin 32, Checked collarTable (5216+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5248 : ∀ k : Fin 32, Checked collarTable (5248+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5280 : ∀ k : Fin 32, Checked collarTable (5280+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5312 : ∀ k : Fin 32, Checked collarTable (5312+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5344 : ∀ k : Fin 32, Checked collarTable (5344+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5376 : ∀ k : Fin 32, Checked collarTable (5376+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5408 : ∀ k : Fin 32, Checked collarTable (5408+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5440 : ∀ k : Fin 32, Checked collarTable (5440+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5472 : ∀ k : Fin 32, Checked collarTable (5472+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5504 : ∀ k : Fin 32, Checked collarTable (5504+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5536 : ∀ k : Fin 32, Checked collarTable (5536+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5568 : ∀ k : Fin 32, Checked collarTable (5568+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5600 : ∀ k : Fin 32, Checked collarTable (5600+k.val) := by
  decide +kernel

theorem block10 (i : Nat) (lo : 5120 ≤ i) (hi : i < 5632) :
    Checked collarTable i := by
  by_cases h5120 : i < 5152
  · have p := page_5120 ⟨i-5120, by omega⟩
    simpa only [show 5120+(i-5120)=i by omega] using p
  by_cases h5152 : i < 5184
  · have p := page_5152 ⟨i-5152, by omega⟩
    simpa only [show 5152+(i-5152)=i by omega] using p
  by_cases h5184 : i < 5216
  · have p := page_5184 ⟨i-5184, by omega⟩
    simpa only [show 5184+(i-5184)=i by omega] using p
  by_cases h5216 : i < 5248
  · have p := page_5216 ⟨i-5216, by omega⟩
    simpa only [show 5216+(i-5216)=i by omega] using p
  by_cases h5248 : i < 5280
  · have p := page_5248 ⟨i-5248, by omega⟩
    simpa only [show 5248+(i-5248)=i by omega] using p
  by_cases h5280 : i < 5312
  · have p := page_5280 ⟨i-5280, by omega⟩
    simpa only [show 5280+(i-5280)=i by omega] using p
  by_cases h5312 : i < 5344
  · have p := page_5312 ⟨i-5312, by omega⟩
    simpa only [show 5312+(i-5312)=i by omega] using p
  by_cases h5344 : i < 5376
  · have p := page_5344 ⟨i-5344, by omega⟩
    simpa only [show 5344+(i-5344)=i by omega] using p
  by_cases h5376 : i < 5408
  · have p := page_5376 ⟨i-5376, by omega⟩
    simpa only [show 5376+(i-5376)=i by omega] using p
  by_cases h5408 : i < 5440
  · have p := page_5408 ⟨i-5408, by omega⟩
    simpa only [show 5408+(i-5408)=i by omega] using p
  by_cases h5440 : i < 5472
  · have p := page_5440 ⟨i-5440, by omega⟩
    simpa only [show 5440+(i-5440)=i by omega] using p
  by_cases h5472 : i < 5504
  · have p := page_5472 ⟨i-5472, by omega⟩
    simpa only [show 5472+(i-5472)=i by omega] using p
  by_cases h5504 : i < 5536
  · have p := page_5504 ⟨i-5504, by omega⟩
    simpa only [show 5504+(i-5504)=i by omega] using p
  by_cases h5536 : i < 5568
  · have p := page_5536 ⟨i-5536, by omega⟩
    simpa only [show 5536+(i-5536)=i by omega] using p
  by_cases h5568 : i < 5600
  · have p := page_5568 ⟨i-5568, by omega⟩
    simpa only [show 5568+(i-5568)=i by omega] using p
  by_cases h5600 : i < 5632
  · have p := page_5600 ⟨i-5600, by omega⟩
    simpa only [show 5600+(i-5600)=i by omega] using p
  omega

#print axioms block10

end W51.RightCollar
