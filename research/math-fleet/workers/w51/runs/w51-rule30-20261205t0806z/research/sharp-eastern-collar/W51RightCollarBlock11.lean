import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5632 : ∀ k : Fin 32, Checked collarTable (5632+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5664 : ∀ k : Fin 32, Checked collarTable (5664+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5696 : ∀ k : Fin 32, Checked collarTable (5696+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5728 : ∀ k : Fin 32, Checked collarTable (5728+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5760 : ∀ k : Fin 32, Checked collarTable (5760+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5792 : ∀ k : Fin 32, Checked collarTable (5792+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5824 : ∀ k : Fin 32, Checked collarTable (5824+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5856 : ∀ k : Fin 32, Checked collarTable (5856+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5888 : ∀ k : Fin 32, Checked collarTable (5888+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5920 : ∀ k : Fin 32, Checked collarTable (5920+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5952 : ∀ k : Fin 32, Checked collarTable (5952+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_5984 : ∀ k : Fin 32, Checked collarTable (5984+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6016 : ∀ k : Fin 32, Checked collarTable (6016+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6048 : ∀ k : Fin 32, Checked collarTable (6048+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6080 : ∀ k : Fin 32, Checked collarTable (6080+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6112 : ∀ k : Fin 32, Checked collarTable (6112+k.val) := by
  decide +kernel

theorem block11 (i : Nat) (lo : 5632 ≤ i) (hi : i < 6144) :
    Checked collarTable i := by
  by_cases h5632 : i < 5664
  · have p := page_5632 ⟨i-5632, by omega⟩
    simpa only [show 5632+(i-5632)=i by omega] using p
  by_cases h5664 : i < 5696
  · have p := page_5664 ⟨i-5664, by omega⟩
    simpa only [show 5664+(i-5664)=i by omega] using p
  by_cases h5696 : i < 5728
  · have p := page_5696 ⟨i-5696, by omega⟩
    simpa only [show 5696+(i-5696)=i by omega] using p
  by_cases h5728 : i < 5760
  · have p := page_5728 ⟨i-5728, by omega⟩
    simpa only [show 5728+(i-5728)=i by omega] using p
  by_cases h5760 : i < 5792
  · have p := page_5760 ⟨i-5760, by omega⟩
    simpa only [show 5760+(i-5760)=i by omega] using p
  by_cases h5792 : i < 5824
  · have p := page_5792 ⟨i-5792, by omega⟩
    simpa only [show 5792+(i-5792)=i by omega] using p
  by_cases h5824 : i < 5856
  · have p := page_5824 ⟨i-5824, by omega⟩
    simpa only [show 5824+(i-5824)=i by omega] using p
  by_cases h5856 : i < 5888
  · have p := page_5856 ⟨i-5856, by omega⟩
    simpa only [show 5856+(i-5856)=i by omega] using p
  by_cases h5888 : i < 5920
  · have p := page_5888 ⟨i-5888, by omega⟩
    simpa only [show 5888+(i-5888)=i by omega] using p
  by_cases h5920 : i < 5952
  · have p := page_5920 ⟨i-5920, by omega⟩
    simpa only [show 5920+(i-5920)=i by omega] using p
  by_cases h5952 : i < 5984
  · have p := page_5952 ⟨i-5952, by omega⟩
    simpa only [show 5952+(i-5952)=i by omega] using p
  by_cases h5984 : i < 6016
  · have p := page_5984 ⟨i-5984, by omega⟩
    simpa only [show 5984+(i-5984)=i by omega] using p
  by_cases h6016 : i < 6048
  · have p := page_6016 ⟨i-6016, by omega⟩
    simpa only [show 6016+(i-6016)=i by omega] using p
  by_cases h6048 : i < 6080
  · have p := page_6048 ⟨i-6048, by omega⟩
    simpa only [show 6048+(i-6048)=i by omega] using p
  by_cases h6080 : i < 6112
  · have p := page_6080 ⟨i-6080, by omega⟩
    simpa only [show 6080+(i-6080)=i by omega] using p
  by_cases h6112 : i < 6144
  · have p := page_6112 ⟨i-6112, by omega⟩
    simpa only [show 6112+(i-6112)=i by omega] using p
  omega

#print axioms block11

end W51.RightCollar
