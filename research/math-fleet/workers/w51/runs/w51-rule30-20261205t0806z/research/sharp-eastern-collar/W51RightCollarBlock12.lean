import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6144 : ∀ k : Fin 32, Checked collarTable (6144+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6176 : ∀ k : Fin 32, Checked collarTable (6176+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6208 : ∀ k : Fin 32, Checked collarTable (6208+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6240 : ∀ k : Fin 32, Checked collarTable (6240+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6272 : ∀ k : Fin 32, Checked collarTable (6272+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6304 : ∀ k : Fin 32, Checked collarTable (6304+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6336 : ∀ k : Fin 32, Checked collarTable (6336+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6368 : ∀ k : Fin 32, Checked collarTable (6368+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6400 : ∀ k : Fin 32, Checked collarTable (6400+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6432 : ∀ k : Fin 32, Checked collarTable (6432+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6464 : ∀ k : Fin 32, Checked collarTable (6464+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6496 : ∀ k : Fin 32, Checked collarTable (6496+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6528 : ∀ k : Fin 32, Checked collarTable (6528+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6560 : ∀ k : Fin 32, Checked collarTable (6560+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6592 : ∀ k : Fin 32, Checked collarTable (6592+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6624 : ∀ k : Fin 32, Checked collarTable (6624+k.val) := by
  decide +kernel

theorem block12 (i : Nat) (lo : 6144 ≤ i) (hi : i < 6656) :
    Checked collarTable i := by
  by_cases h6144 : i < 6176
  · have p := page_6144 ⟨i-6144, by omega⟩
    simpa only [show 6144+(i-6144)=i by omega] using p
  by_cases h6176 : i < 6208
  · have p := page_6176 ⟨i-6176, by omega⟩
    simpa only [show 6176+(i-6176)=i by omega] using p
  by_cases h6208 : i < 6240
  · have p := page_6208 ⟨i-6208, by omega⟩
    simpa only [show 6208+(i-6208)=i by omega] using p
  by_cases h6240 : i < 6272
  · have p := page_6240 ⟨i-6240, by omega⟩
    simpa only [show 6240+(i-6240)=i by omega] using p
  by_cases h6272 : i < 6304
  · have p := page_6272 ⟨i-6272, by omega⟩
    simpa only [show 6272+(i-6272)=i by omega] using p
  by_cases h6304 : i < 6336
  · have p := page_6304 ⟨i-6304, by omega⟩
    simpa only [show 6304+(i-6304)=i by omega] using p
  by_cases h6336 : i < 6368
  · have p := page_6336 ⟨i-6336, by omega⟩
    simpa only [show 6336+(i-6336)=i by omega] using p
  by_cases h6368 : i < 6400
  · have p := page_6368 ⟨i-6368, by omega⟩
    simpa only [show 6368+(i-6368)=i by omega] using p
  by_cases h6400 : i < 6432
  · have p := page_6400 ⟨i-6400, by omega⟩
    simpa only [show 6400+(i-6400)=i by omega] using p
  by_cases h6432 : i < 6464
  · have p := page_6432 ⟨i-6432, by omega⟩
    simpa only [show 6432+(i-6432)=i by omega] using p
  by_cases h6464 : i < 6496
  · have p := page_6464 ⟨i-6464, by omega⟩
    simpa only [show 6464+(i-6464)=i by omega] using p
  by_cases h6496 : i < 6528
  · have p := page_6496 ⟨i-6496, by omega⟩
    simpa only [show 6496+(i-6496)=i by omega] using p
  by_cases h6528 : i < 6560
  · have p := page_6528 ⟨i-6528, by omega⟩
    simpa only [show 6528+(i-6528)=i by omega] using p
  by_cases h6560 : i < 6592
  · have p := page_6560 ⟨i-6560, by omega⟩
    simpa only [show 6560+(i-6560)=i by omega] using p
  by_cases h6592 : i < 6624
  · have p := page_6592 ⟨i-6592, by omega⟩
    simpa only [show 6592+(i-6592)=i by omega] using p
  by_cases h6624 : i < 6656
  · have p := page_6624 ⟨i-6624, by omega⟩
    simpa only [show 6624+(i-6624)=i by omega] using p
  omega

#print axioms block12

end W51.RightCollar
