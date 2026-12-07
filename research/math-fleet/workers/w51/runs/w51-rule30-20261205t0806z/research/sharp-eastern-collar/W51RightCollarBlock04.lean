import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2048 : ∀ k : Fin 32, Checked collarTable (2048+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2080 : ∀ k : Fin 32, Checked collarTable (2080+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2112 : ∀ k : Fin 32, Checked collarTable (2112+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2144 : ∀ k : Fin 32, Checked collarTable (2144+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2176 : ∀ k : Fin 32, Checked collarTable (2176+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2208 : ∀ k : Fin 32, Checked collarTable (2208+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2240 : ∀ k : Fin 32, Checked collarTable (2240+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2272 : ∀ k : Fin 32, Checked collarTable (2272+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2304 : ∀ k : Fin 32, Checked collarTable (2304+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2336 : ∀ k : Fin 32, Checked collarTable (2336+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2368 : ∀ k : Fin 32, Checked collarTable (2368+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2400 : ∀ k : Fin 32, Checked collarTable (2400+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2432 : ∀ k : Fin 32, Checked collarTable (2432+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2464 : ∀ k : Fin 32, Checked collarTable (2464+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2496 : ∀ k : Fin 32, Checked collarTable (2496+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2528 : ∀ k : Fin 32, Checked collarTable (2528+k.val) := by
  decide +kernel

theorem block04 (i : Nat) (lo : 2048 ≤ i) (hi : i < 2560) :
    Checked collarTable i := by
  by_cases h2048 : i < 2080
  · have p := page_2048 ⟨i-2048, by omega⟩
    simpa only [show 2048+(i-2048)=i by omega] using p
  by_cases h2080 : i < 2112
  · have p := page_2080 ⟨i-2080, by omega⟩
    simpa only [show 2080+(i-2080)=i by omega] using p
  by_cases h2112 : i < 2144
  · have p := page_2112 ⟨i-2112, by omega⟩
    simpa only [show 2112+(i-2112)=i by omega] using p
  by_cases h2144 : i < 2176
  · have p := page_2144 ⟨i-2144, by omega⟩
    simpa only [show 2144+(i-2144)=i by omega] using p
  by_cases h2176 : i < 2208
  · have p := page_2176 ⟨i-2176, by omega⟩
    simpa only [show 2176+(i-2176)=i by omega] using p
  by_cases h2208 : i < 2240
  · have p := page_2208 ⟨i-2208, by omega⟩
    simpa only [show 2208+(i-2208)=i by omega] using p
  by_cases h2240 : i < 2272
  · have p := page_2240 ⟨i-2240, by omega⟩
    simpa only [show 2240+(i-2240)=i by omega] using p
  by_cases h2272 : i < 2304
  · have p := page_2272 ⟨i-2272, by omega⟩
    simpa only [show 2272+(i-2272)=i by omega] using p
  by_cases h2304 : i < 2336
  · have p := page_2304 ⟨i-2304, by omega⟩
    simpa only [show 2304+(i-2304)=i by omega] using p
  by_cases h2336 : i < 2368
  · have p := page_2336 ⟨i-2336, by omega⟩
    simpa only [show 2336+(i-2336)=i by omega] using p
  by_cases h2368 : i < 2400
  · have p := page_2368 ⟨i-2368, by omega⟩
    simpa only [show 2368+(i-2368)=i by omega] using p
  by_cases h2400 : i < 2432
  · have p := page_2400 ⟨i-2400, by omega⟩
    simpa only [show 2400+(i-2400)=i by omega] using p
  by_cases h2432 : i < 2464
  · have p := page_2432 ⟨i-2432, by omega⟩
    simpa only [show 2432+(i-2432)=i by omega] using p
  by_cases h2464 : i < 2496
  · have p := page_2464 ⟨i-2464, by omega⟩
    simpa only [show 2464+(i-2464)=i by omega] using p
  by_cases h2496 : i < 2528
  · have p := page_2496 ⟨i-2496, by omega⟩
    simpa only [show 2496+(i-2496)=i by omega] using p
  by_cases h2528 : i < 2560
  · have p := page_2528 ⟨i-2528, by omega⟩
    simpa only [show 2528+(i-2528)=i by omega] using p
  omega

#print axioms block04

end W51.RightCollar
