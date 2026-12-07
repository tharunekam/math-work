import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6656 : ∀ k : Fin 32, Checked collarTable (6656+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6688 : ∀ k : Fin 32, Checked collarTable (6688+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6720 : ∀ k : Fin 32, Checked collarTable (6720+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6752 : ∀ k : Fin 32, Checked collarTable (6752+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6784 : ∀ k : Fin 32, Checked collarTable (6784+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6816 : ∀ k : Fin 32, Checked collarTable (6816+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6848 : ∀ k : Fin 32, Checked collarTable (6848+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6880 : ∀ k : Fin 32, Checked collarTable (6880+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6912 : ∀ k : Fin 32, Checked collarTable (6912+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6944 : ∀ k : Fin 32, Checked collarTable (6944+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_6976 : ∀ k : Fin 32, Checked collarTable (6976+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7008 : ∀ k : Fin 32, Checked collarTable (7008+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7040 : ∀ k : Fin 32, Checked collarTable (7040+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7072 : ∀ k : Fin 32, Checked collarTable (7072+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7104 : ∀ k : Fin 32, Checked collarTable (7104+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_7136 : ∀ k : Fin 32, Checked collarTable (7136+k.val) := by
  decide +kernel

theorem block13 (i : Nat) (lo : 6656 ≤ i) (hi : i < 7168) :
    Checked collarTable i := by
  by_cases h6656 : i < 6688
  · have p := page_6656 ⟨i-6656, by omega⟩
    simpa only [show 6656+(i-6656)=i by omega] using p
  by_cases h6688 : i < 6720
  · have p := page_6688 ⟨i-6688, by omega⟩
    simpa only [show 6688+(i-6688)=i by omega] using p
  by_cases h6720 : i < 6752
  · have p := page_6720 ⟨i-6720, by omega⟩
    simpa only [show 6720+(i-6720)=i by omega] using p
  by_cases h6752 : i < 6784
  · have p := page_6752 ⟨i-6752, by omega⟩
    simpa only [show 6752+(i-6752)=i by omega] using p
  by_cases h6784 : i < 6816
  · have p := page_6784 ⟨i-6784, by omega⟩
    simpa only [show 6784+(i-6784)=i by omega] using p
  by_cases h6816 : i < 6848
  · have p := page_6816 ⟨i-6816, by omega⟩
    simpa only [show 6816+(i-6816)=i by omega] using p
  by_cases h6848 : i < 6880
  · have p := page_6848 ⟨i-6848, by omega⟩
    simpa only [show 6848+(i-6848)=i by omega] using p
  by_cases h6880 : i < 6912
  · have p := page_6880 ⟨i-6880, by omega⟩
    simpa only [show 6880+(i-6880)=i by omega] using p
  by_cases h6912 : i < 6944
  · have p := page_6912 ⟨i-6912, by omega⟩
    simpa only [show 6912+(i-6912)=i by omega] using p
  by_cases h6944 : i < 6976
  · have p := page_6944 ⟨i-6944, by omega⟩
    simpa only [show 6944+(i-6944)=i by omega] using p
  by_cases h6976 : i < 7008
  · have p := page_6976 ⟨i-6976, by omega⟩
    simpa only [show 6976+(i-6976)=i by omega] using p
  by_cases h7008 : i < 7040
  · have p := page_7008 ⟨i-7008, by omega⟩
    simpa only [show 7008+(i-7008)=i by omega] using p
  by_cases h7040 : i < 7072
  · have p := page_7040 ⟨i-7040, by omega⟩
    simpa only [show 7040+(i-7040)=i by omega] using p
  by_cases h7072 : i < 7104
  · have p := page_7072 ⟨i-7072, by omega⟩
    simpa only [show 7072+(i-7072)=i by omega] using p
  by_cases h7104 : i < 7136
  · have p := page_7104 ⟨i-7104, by omega⟩
    simpa only [show 7104+(i-7104)=i by omega] using p
  by_cases h7136 : i < 7168
  · have p := page_7136 ⟨i-7136, by omega⟩
    simpa only [show 7136+(i-7136)=i by omega] using p
  omega

#print axioms block13

end W51.RightCollar
