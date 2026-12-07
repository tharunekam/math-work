import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3072 : ∀ k : Fin 32, Checked collarTable (3072+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3104 : ∀ k : Fin 32, Checked collarTable (3104+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3136 : ∀ k : Fin 32, Checked collarTable (3136+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3168 : ∀ k : Fin 32, Checked collarTable (3168+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3200 : ∀ k : Fin 32, Checked collarTable (3200+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3232 : ∀ k : Fin 32, Checked collarTable (3232+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3264 : ∀ k : Fin 32, Checked collarTable (3264+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3296 : ∀ k : Fin 32, Checked collarTable (3296+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3328 : ∀ k : Fin 32, Checked collarTable (3328+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3360 : ∀ k : Fin 32, Checked collarTable (3360+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3392 : ∀ k : Fin 32, Checked collarTable (3392+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3424 : ∀ k : Fin 32, Checked collarTable (3424+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3456 : ∀ k : Fin 32, Checked collarTable (3456+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3488 : ∀ k : Fin 32, Checked collarTable (3488+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3520 : ∀ k : Fin 32, Checked collarTable (3520+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3552 : ∀ k : Fin 32, Checked collarTable (3552+k.val) := by
  decide +kernel

theorem block06 (i : Nat) (lo : 3072 ≤ i) (hi : i < 3584) :
    Checked collarTable i := by
  by_cases h3072 : i < 3104
  · have p := page_3072 ⟨i-3072, by omega⟩
    simpa only [show 3072+(i-3072)=i by omega] using p
  by_cases h3104 : i < 3136
  · have p := page_3104 ⟨i-3104, by omega⟩
    simpa only [show 3104+(i-3104)=i by omega] using p
  by_cases h3136 : i < 3168
  · have p := page_3136 ⟨i-3136, by omega⟩
    simpa only [show 3136+(i-3136)=i by omega] using p
  by_cases h3168 : i < 3200
  · have p := page_3168 ⟨i-3168, by omega⟩
    simpa only [show 3168+(i-3168)=i by omega] using p
  by_cases h3200 : i < 3232
  · have p := page_3200 ⟨i-3200, by omega⟩
    simpa only [show 3200+(i-3200)=i by omega] using p
  by_cases h3232 : i < 3264
  · have p := page_3232 ⟨i-3232, by omega⟩
    simpa only [show 3232+(i-3232)=i by omega] using p
  by_cases h3264 : i < 3296
  · have p := page_3264 ⟨i-3264, by omega⟩
    simpa only [show 3264+(i-3264)=i by omega] using p
  by_cases h3296 : i < 3328
  · have p := page_3296 ⟨i-3296, by omega⟩
    simpa only [show 3296+(i-3296)=i by omega] using p
  by_cases h3328 : i < 3360
  · have p := page_3328 ⟨i-3328, by omega⟩
    simpa only [show 3328+(i-3328)=i by omega] using p
  by_cases h3360 : i < 3392
  · have p := page_3360 ⟨i-3360, by omega⟩
    simpa only [show 3360+(i-3360)=i by omega] using p
  by_cases h3392 : i < 3424
  · have p := page_3392 ⟨i-3392, by omega⟩
    simpa only [show 3392+(i-3392)=i by omega] using p
  by_cases h3424 : i < 3456
  · have p := page_3424 ⟨i-3424, by omega⟩
    simpa only [show 3424+(i-3424)=i by omega] using p
  by_cases h3456 : i < 3488
  · have p := page_3456 ⟨i-3456, by omega⟩
    simpa only [show 3456+(i-3456)=i by omega] using p
  by_cases h3488 : i < 3520
  · have p := page_3488 ⟨i-3488, by omega⟩
    simpa only [show 3488+(i-3488)=i by omega] using p
  by_cases h3520 : i < 3552
  · have p := page_3520 ⟨i-3520, by omega⟩
    simpa only [show 3520+(i-3520)=i by omega] using p
  by_cases h3552 : i < 3584
  · have p := page_3552 ⟨i-3552, by omega⟩
    simpa only [show 3552+(i-3552)=i by omega] using p
  omega

#print axioms block06

end W51.RightCollar
