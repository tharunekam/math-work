import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_512 : ∀ k : Fin 32, Checked collarTable (512+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_544 : ∀ k : Fin 32, Checked collarTable (544+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_576 : ∀ k : Fin 32, Checked collarTable (576+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_608 : ∀ k : Fin 32, Checked collarTable (608+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_640 : ∀ k : Fin 32, Checked collarTable (640+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_672 : ∀ k : Fin 32, Checked collarTable (672+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_704 : ∀ k : Fin 32, Checked collarTable (704+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_736 : ∀ k : Fin 32, Checked collarTable (736+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_768 : ∀ k : Fin 32, Checked collarTable (768+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_800 : ∀ k : Fin 32, Checked collarTable (800+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_832 : ∀ k : Fin 32, Checked collarTable (832+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_864 : ∀ k : Fin 32, Checked collarTable (864+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_896 : ∀ k : Fin 32, Checked collarTable (896+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_928 : ∀ k : Fin 32, Checked collarTable (928+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_960 : ∀ k : Fin 32, Checked collarTable (960+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_992 : ∀ k : Fin 32, Checked collarTable (992+k.val) := by
  decide +kernel

theorem block01 (i : Nat) (lo : 512 ≤ i) (hi : i < 1024) :
    Checked collarTable i := by
  by_cases h512 : i < 544
  · have p := page_512 ⟨i-512, by omega⟩
    simpa only [show 512+(i-512)=i by omega] using p
  by_cases h544 : i < 576
  · have p := page_544 ⟨i-544, by omega⟩
    simpa only [show 544+(i-544)=i by omega] using p
  by_cases h576 : i < 608
  · have p := page_576 ⟨i-576, by omega⟩
    simpa only [show 576+(i-576)=i by omega] using p
  by_cases h608 : i < 640
  · have p := page_608 ⟨i-608, by omega⟩
    simpa only [show 608+(i-608)=i by omega] using p
  by_cases h640 : i < 672
  · have p := page_640 ⟨i-640, by omega⟩
    simpa only [show 640+(i-640)=i by omega] using p
  by_cases h672 : i < 704
  · have p := page_672 ⟨i-672, by omega⟩
    simpa only [show 672+(i-672)=i by omega] using p
  by_cases h704 : i < 736
  · have p := page_704 ⟨i-704, by omega⟩
    simpa only [show 704+(i-704)=i by omega] using p
  by_cases h736 : i < 768
  · have p := page_736 ⟨i-736, by omega⟩
    simpa only [show 736+(i-736)=i by omega] using p
  by_cases h768 : i < 800
  · have p := page_768 ⟨i-768, by omega⟩
    simpa only [show 768+(i-768)=i by omega] using p
  by_cases h800 : i < 832
  · have p := page_800 ⟨i-800, by omega⟩
    simpa only [show 800+(i-800)=i by omega] using p
  by_cases h832 : i < 864
  · have p := page_832 ⟨i-832, by omega⟩
    simpa only [show 832+(i-832)=i by omega] using p
  by_cases h864 : i < 896
  · have p := page_864 ⟨i-864, by omega⟩
    simpa only [show 864+(i-864)=i by omega] using p
  by_cases h896 : i < 928
  · have p := page_896 ⟨i-896, by omega⟩
    simpa only [show 896+(i-896)=i by omega] using p
  by_cases h928 : i < 960
  · have p := page_928 ⟨i-928, by omega⟩
    simpa only [show 928+(i-928)=i by omega] using p
  by_cases h960 : i < 992
  · have p := page_960 ⟨i-960, by omega⟩
    simpa only [show 960+(i-960)=i by omega] using p
  by_cases h992 : i < 1024
  · have p := page_992 ⟨i-992, by omega⟩
    simpa only [show 992+(i-992)=i by omega] using p
  omega

#print axioms block01

end W51.RightCollar
