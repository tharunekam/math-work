import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4608 : ∀ k : Fin 32, Checked collarTable (4608+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4640 : ∀ k : Fin 32, Checked collarTable (4640+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4672 : ∀ k : Fin 32, Checked collarTable (4672+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4704 : ∀ k : Fin 32, Checked collarTable (4704+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4736 : ∀ k : Fin 32, Checked collarTable (4736+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4768 : ∀ k : Fin 32, Checked collarTable (4768+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4800 : ∀ k : Fin 32, Checked collarTable (4800+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4832 : ∀ k : Fin 32, Checked collarTable (4832+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4864 : ∀ k : Fin 32, Checked collarTable (4864+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4896 : ∀ k : Fin 32, Checked collarTable (4896+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4928 : ∀ k : Fin 32, Checked collarTable (4928+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4960 : ∀ k : Fin 32, Checked collarTable (4960+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4992 : ∀ k : Fin 32, Checked collarTable (4992+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5024 : ∀ k : Fin 32, Checked collarTable (5024+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5056 : ∀ k : Fin 32, Checked collarTable (5056+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5088 : ∀ k : Fin 32, Checked collarTable (5088+k.val) := by
  decide +kernel

theorem block09 (i : Nat) (lo : 4608 ≤ i) (hi : i < 5120) :
    Checked collarTable i := by
  by_cases h4608 : i < 4640
  · have p := page_4608 ⟨i-4608, by omega⟩
    simpa only [show 4608+(i-4608)=i by omega] using p
  by_cases h4640 : i < 4672
  · have p := page_4640 ⟨i-4640, by omega⟩
    simpa only [show 4640+(i-4640)=i by omega] using p
  by_cases h4672 : i < 4704
  · have p := page_4672 ⟨i-4672, by omega⟩
    simpa only [show 4672+(i-4672)=i by omega] using p
  by_cases h4704 : i < 4736
  · have p := page_4704 ⟨i-4704, by omega⟩
    simpa only [show 4704+(i-4704)=i by omega] using p
  by_cases h4736 : i < 4768
  · have p := page_4736 ⟨i-4736, by omega⟩
    simpa only [show 4736+(i-4736)=i by omega] using p
  by_cases h4768 : i < 4800
  · have p := page_4768 ⟨i-4768, by omega⟩
    simpa only [show 4768+(i-4768)=i by omega] using p
  by_cases h4800 : i < 4832
  · have p := page_4800 ⟨i-4800, by omega⟩
    simpa only [show 4800+(i-4800)=i by omega] using p
  by_cases h4832 : i < 4864
  · have p := page_4832 ⟨i-4832, by omega⟩
    simpa only [show 4832+(i-4832)=i by omega] using p
  by_cases h4864 : i < 4896
  · have p := page_4864 ⟨i-4864, by omega⟩
    simpa only [show 4864+(i-4864)=i by omega] using p
  by_cases h4896 : i < 4928
  · have p := page_4896 ⟨i-4896, by omega⟩
    simpa only [show 4896+(i-4896)=i by omega] using p
  by_cases h4928 : i < 4960
  · have p := page_4928 ⟨i-4928, by omega⟩
    simpa only [show 4928+(i-4928)=i by omega] using p
  by_cases h4960 : i < 4992
  · have p := page_4960 ⟨i-4960, by omega⟩
    simpa only [show 4960+(i-4960)=i by omega] using p
  by_cases h4992 : i < 5024
  · have p := page_4992 ⟨i-4992, by omega⟩
    simpa only [show 4992+(i-4992)=i by omega] using p
  by_cases h5024 : i < 5056
  · have p := page_5024 ⟨i-5024, by omega⟩
    simpa only [show 5024+(i-5024)=i by omega] using p
  by_cases h5056 : i < 5088
  · have p := page_5056 ⟨i-5056, by omega⟩
    simpa only [show 5056+(i-5056)=i by omega] using p
  by_cases h5088 : i < 5120
  · have p := page_5088 ⟨i-5088, by omega⟩
    simpa only [show 5088+(i-5088)=i by omega] using p
  omega

#print axioms block09

end W51.RightCollar
