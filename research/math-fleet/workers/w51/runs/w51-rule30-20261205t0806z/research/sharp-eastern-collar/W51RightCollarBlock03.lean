import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1536 : ∀ k : Fin 32, Checked collarTable (1536+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1568 : ∀ k : Fin 32, Checked collarTable (1568+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1600 : ∀ k : Fin 32, Checked collarTable (1600+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1632 : ∀ k : Fin 32, Checked collarTable (1632+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1664 : ∀ k : Fin 32, Checked collarTable (1664+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1696 : ∀ k : Fin 32, Checked collarTable (1696+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1728 : ∀ k : Fin 32, Checked collarTable (1728+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1760 : ∀ k : Fin 32, Checked collarTable (1760+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1792 : ∀ k : Fin 32, Checked collarTable (1792+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1824 : ∀ k : Fin 32, Checked collarTable (1824+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1856 : ∀ k : Fin 32, Checked collarTable (1856+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1888 : ∀ k : Fin 32, Checked collarTable (1888+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1920 : ∀ k : Fin 32, Checked collarTable (1920+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1952 : ∀ k : Fin 32, Checked collarTable (1952+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_1984 : ∀ k : Fin 32, Checked collarTable (1984+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2016 : ∀ k : Fin 32, Checked collarTable (2016+k.val) := by
  decide +kernel

theorem block03 (i : Nat) (lo : 1536 ≤ i) (hi : i < 2048) :
    Checked collarTable i := by
  by_cases h1536 : i < 1568
  · have p := page_1536 ⟨i-1536, by omega⟩
    simpa only [show 1536+(i-1536)=i by omega] using p
  by_cases h1568 : i < 1600
  · have p := page_1568 ⟨i-1568, by omega⟩
    simpa only [show 1568+(i-1568)=i by omega] using p
  by_cases h1600 : i < 1632
  · have p := page_1600 ⟨i-1600, by omega⟩
    simpa only [show 1600+(i-1600)=i by omega] using p
  by_cases h1632 : i < 1664
  · have p := page_1632 ⟨i-1632, by omega⟩
    simpa only [show 1632+(i-1632)=i by omega] using p
  by_cases h1664 : i < 1696
  · have p := page_1664 ⟨i-1664, by omega⟩
    simpa only [show 1664+(i-1664)=i by omega] using p
  by_cases h1696 : i < 1728
  · have p := page_1696 ⟨i-1696, by omega⟩
    simpa only [show 1696+(i-1696)=i by omega] using p
  by_cases h1728 : i < 1760
  · have p := page_1728 ⟨i-1728, by omega⟩
    simpa only [show 1728+(i-1728)=i by omega] using p
  by_cases h1760 : i < 1792
  · have p := page_1760 ⟨i-1760, by omega⟩
    simpa only [show 1760+(i-1760)=i by omega] using p
  by_cases h1792 : i < 1824
  · have p := page_1792 ⟨i-1792, by omega⟩
    simpa only [show 1792+(i-1792)=i by omega] using p
  by_cases h1824 : i < 1856
  · have p := page_1824 ⟨i-1824, by omega⟩
    simpa only [show 1824+(i-1824)=i by omega] using p
  by_cases h1856 : i < 1888
  · have p := page_1856 ⟨i-1856, by omega⟩
    simpa only [show 1856+(i-1856)=i by omega] using p
  by_cases h1888 : i < 1920
  · have p := page_1888 ⟨i-1888, by omega⟩
    simpa only [show 1888+(i-1888)=i by omega] using p
  by_cases h1920 : i < 1952
  · have p := page_1920 ⟨i-1920, by omega⟩
    simpa only [show 1920+(i-1920)=i by omega] using p
  by_cases h1952 : i < 1984
  · have p := page_1952 ⟨i-1952, by omega⟩
    simpa only [show 1952+(i-1952)=i by omega] using p
  by_cases h1984 : i < 2016
  · have p := page_1984 ⟨i-1984, by omega⟩
    simpa only [show 1984+(i-1984)=i by omega] using p
  by_cases h2016 : i < 2048
  · have p := page_2016 ⟨i-2016, by omega⟩
    simpa only [show 2016+(i-2016)=i by omega] using p
  omega

#print axioms block03

end W51.RightCollar
