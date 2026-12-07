import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7168 : ∀ k : Fin 32, Checked collarTable (7168+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7200 : ∀ k : Fin 32, Checked collarTable (7200+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7232 : ∀ k : Fin 32, Checked collarTable (7232+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7264 : ∀ k : Fin 32, Checked collarTable (7264+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7296 : ∀ k : Fin 32, Checked collarTable (7296+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7328 : ∀ k : Fin 32, Checked collarTable (7328+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7360 : ∀ k : Fin 32, Checked collarTable (7360+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7392 : ∀ k : Fin 32, Checked collarTable (7392+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7424 : ∀ k : Fin 32, Checked collarTable (7424+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7456 : ∀ k : Fin 32, Checked collarTable (7456+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7488 : ∀ k : Fin 32, Checked collarTable (7488+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7520 : ∀ k : Fin 32, Checked collarTable (7520+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7552 : ∀ k : Fin 32, Checked collarTable (7552+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7584 : ∀ k : Fin 30, Checked collarTable (7584+k.val) := by
  decide +kernel

theorem block14 (i : Nat) (lo : 7168 ≤ i) (hi : i < 7614) :
    Checked collarTable i := by
  by_cases h7168 : i < 7200
  · have p := page_7168 ⟨i-7168, by omega⟩
    simpa only [show 7168+(i-7168)=i by omega] using p
  by_cases h7200 : i < 7232
  · have p := page_7200 ⟨i-7200, by omega⟩
    simpa only [show 7200+(i-7200)=i by omega] using p
  by_cases h7232 : i < 7264
  · have p := page_7232 ⟨i-7232, by omega⟩
    simpa only [show 7232+(i-7232)=i by omega] using p
  by_cases h7264 : i < 7296
  · have p := page_7264 ⟨i-7264, by omega⟩
    simpa only [show 7264+(i-7264)=i by omega] using p
  by_cases h7296 : i < 7328
  · have p := page_7296 ⟨i-7296, by omega⟩
    simpa only [show 7296+(i-7296)=i by omega] using p
  by_cases h7328 : i < 7360
  · have p := page_7328 ⟨i-7328, by omega⟩
    simpa only [show 7328+(i-7328)=i by omega] using p
  by_cases h7360 : i < 7392
  · have p := page_7360 ⟨i-7360, by omega⟩
    simpa only [show 7360+(i-7360)=i by omega] using p
  by_cases h7392 : i < 7424
  · have p := page_7392 ⟨i-7392, by omega⟩
    simpa only [show 7392+(i-7392)=i by omega] using p
  by_cases h7424 : i < 7456
  · have p := page_7424 ⟨i-7424, by omega⟩
    simpa only [show 7424+(i-7424)=i by omega] using p
  by_cases h7456 : i < 7488
  · have p := page_7456 ⟨i-7456, by omega⟩
    simpa only [show 7456+(i-7456)=i by omega] using p
  by_cases h7488 : i < 7520
  · have p := page_7488 ⟨i-7488, by omega⟩
    simpa only [show 7488+(i-7488)=i by omega] using p
  by_cases h7520 : i < 7552
  · have p := page_7520 ⟨i-7520, by omega⟩
    simpa only [show 7520+(i-7520)=i by omega] using p
  by_cases h7552 : i < 7584
  · have p := page_7552 ⟨i-7552, by omega⟩
    simpa only [show 7552+(i-7552)=i by omega] using p
  by_cases h7584 : i < 7614
  · have p := page_7584 ⟨i-7584, by omega⟩
    simpa only [show 7584+(i-7584)=i by omega] using p
  omega

#print axioms block14

end W51.RightCollar
