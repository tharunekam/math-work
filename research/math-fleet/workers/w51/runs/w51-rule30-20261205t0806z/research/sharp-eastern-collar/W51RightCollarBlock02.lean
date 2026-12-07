import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1024 : ∀ k : Fin 32, Checked collarTable (1024+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1056 : ∀ k : Fin 32, Checked collarTable (1056+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1088 : ∀ k : Fin 32, Checked collarTable (1088+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1120 : ∀ k : Fin 32, Checked collarTable (1120+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1152 : ∀ k : Fin 32, Checked collarTable (1152+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1184 : ∀ k : Fin 32, Checked collarTable (1184+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1216 : ∀ k : Fin 32, Checked collarTable (1216+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1248 : ∀ k : Fin 32, Checked collarTable (1248+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1280 : ∀ k : Fin 32, Checked collarTable (1280+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1312 : ∀ k : Fin 32, Checked collarTable (1312+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1344 : ∀ k : Fin 32, Checked collarTable (1344+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1376 : ∀ k : Fin 32, Checked collarTable (1376+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1408 : ∀ k : Fin 32, Checked collarTable (1408+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1440 : ∀ k : Fin 32, Checked collarTable (1440+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1472 : ∀ k : Fin 32, Checked collarTable (1472+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1504 : ∀ k : Fin 32, Checked collarTable (1504+k.val) := by
  decide +kernel

theorem block02 (i : Nat) (lo : 1024 ≤ i) (hi : i < 1536) :
    Checked collarTable i := by
  by_cases h1024 : i < 1056
  · have p := page_1024 ⟨i-1024, by omega⟩
    simpa only [show 1024+(i-1024)=i by omega] using p
  by_cases h1056 : i < 1088
  · have p := page_1056 ⟨i-1056, by omega⟩
    simpa only [show 1056+(i-1056)=i by omega] using p
  by_cases h1088 : i < 1120
  · have p := page_1088 ⟨i-1088, by omega⟩
    simpa only [show 1088+(i-1088)=i by omega] using p
  by_cases h1120 : i < 1152
  · have p := page_1120 ⟨i-1120, by omega⟩
    simpa only [show 1120+(i-1120)=i by omega] using p
  by_cases h1152 : i < 1184
  · have p := page_1152 ⟨i-1152, by omega⟩
    simpa only [show 1152+(i-1152)=i by omega] using p
  by_cases h1184 : i < 1216
  · have p := page_1184 ⟨i-1184, by omega⟩
    simpa only [show 1184+(i-1184)=i by omega] using p
  by_cases h1216 : i < 1248
  · have p := page_1216 ⟨i-1216, by omega⟩
    simpa only [show 1216+(i-1216)=i by omega] using p
  by_cases h1248 : i < 1280
  · have p := page_1248 ⟨i-1248, by omega⟩
    simpa only [show 1248+(i-1248)=i by omega] using p
  by_cases h1280 : i < 1312
  · have p := page_1280 ⟨i-1280, by omega⟩
    simpa only [show 1280+(i-1280)=i by omega] using p
  by_cases h1312 : i < 1344
  · have p := page_1312 ⟨i-1312, by omega⟩
    simpa only [show 1312+(i-1312)=i by omega] using p
  by_cases h1344 : i < 1376
  · have p := page_1344 ⟨i-1344, by omega⟩
    simpa only [show 1344+(i-1344)=i by omega] using p
  by_cases h1376 : i < 1408
  · have p := page_1376 ⟨i-1376, by omega⟩
    simpa only [show 1376+(i-1376)=i by omega] using p
  by_cases h1408 : i < 1440
  · have p := page_1408 ⟨i-1408, by omega⟩
    simpa only [show 1408+(i-1408)=i by omega] using p
  by_cases h1440 : i < 1472
  · have p := page_1440 ⟨i-1440, by omega⟩
    simpa only [show 1440+(i-1440)=i by omega] using p
  by_cases h1472 : i < 1504
  · have p := page_1472 ⟨i-1472, by omega⟩
    simpa only [show 1472+(i-1472)=i by omega] using p
  by_cases h1504 : i < 1536
  · have p := page_1504 ⟨i-1504, by omega⟩
    simpa only [show 1504+(i-1504)=i by omega] using p
  omega

#print axioms block02

end W51.RightCollar
