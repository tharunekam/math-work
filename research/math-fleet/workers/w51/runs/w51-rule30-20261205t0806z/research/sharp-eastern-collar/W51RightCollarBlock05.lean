import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2560 : ∀ k : Fin 32, Checked collarTable (2560+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2592 : ∀ k : Fin 32, Checked collarTable (2592+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2624 : ∀ k : Fin 32, Checked collarTable (2624+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2656 : ∀ k : Fin 32, Checked collarTable (2656+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2688 : ∀ k : Fin 32, Checked collarTable (2688+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2720 : ∀ k : Fin 32, Checked collarTable (2720+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2752 : ∀ k : Fin 32, Checked collarTable (2752+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2784 : ∀ k : Fin 32, Checked collarTable (2784+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2816 : ∀ k : Fin 32, Checked collarTable (2816+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2848 : ∀ k : Fin 32, Checked collarTable (2848+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2880 : ∀ k : Fin 32, Checked collarTable (2880+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2912 : ∀ k : Fin 32, Checked collarTable (2912+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2944 : ∀ k : Fin 32, Checked collarTable (2944+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_2976 : ∀ k : Fin 32, Checked collarTable (2976+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3008 : ∀ k : Fin 32, Checked collarTable (3008+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3040 : ∀ k : Fin 32, Checked collarTable (3040+k.val) := by
  decide +kernel

theorem block05 (i : Nat) (lo : 2560 ≤ i) (hi : i < 3072) :
    Checked collarTable i := by
  by_cases h2560 : i < 2592
  · have p := page_2560 ⟨i-2560, by omega⟩
    simpa only [show 2560+(i-2560)=i by omega] using p
  by_cases h2592 : i < 2624
  · have p := page_2592 ⟨i-2592, by omega⟩
    simpa only [show 2592+(i-2592)=i by omega] using p
  by_cases h2624 : i < 2656
  · have p := page_2624 ⟨i-2624, by omega⟩
    simpa only [show 2624+(i-2624)=i by omega] using p
  by_cases h2656 : i < 2688
  · have p := page_2656 ⟨i-2656, by omega⟩
    simpa only [show 2656+(i-2656)=i by omega] using p
  by_cases h2688 : i < 2720
  · have p := page_2688 ⟨i-2688, by omega⟩
    simpa only [show 2688+(i-2688)=i by omega] using p
  by_cases h2720 : i < 2752
  · have p := page_2720 ⟨i-2720, by omega⟩
    simpa only [show 2720+(i-2720)=i by omega] using p
  by_cases h2752 : i < 2784
  · have p := page_2752 ⟨i-2752, by omega⟩
    simpa only [show 2752+(i-2752)=i by omega] using p
  by_cases h2784 : i < 2816
  · have p := page_2784 ⟨i-2784, by omega⟩
    simpa only [show 2784+(i-2784)=i by omega] using p
  by_cases h2816 : i < 2848
  · have p := page_2816 ⟨i-2816, by omega⟩
    simpa only [show 2816+(i-2816)=i by omega] using p
  by_cases h2848 : i < 2880
  · have p := page_2848 ⟨i-2848, by omega⟩
    simpa only [show 2848+(i-2848)=i by omega] using p
  by_cases h2880 : i < 2912
  · have p := page_2880 ⟨i-2880, by omega⟩
    simpa only [show 2880+(i-2880)=i by omega] using p
  by_cases h2912 : i < 2944
  · have p := page_2912 ⟨i-2912, by omega⟩
    simpa only [show 2912+(i-2912)=i by omega] using p
  by_cases h2944 : i < 2976
  · have p := page_2944 ⟨i-2944, by omega⟩
    simpa only [show 2944+(i-2944)=i by omega] using p
  by_cases h2976 : i < 3008
  · have p := page_2976 ⟨i-2976, by omega⟩
    simpa only [show 2976+(i-2976)=i by omega] using p
  by_cases h3008 : i < 3040
  · have p := page_3008 ⟨i-3008, by omega⟩
    simpa only [show 3008+(i-3008)=i by omega] using p
  by_cases h3040 : i < 3072
  · have p := page_3040 ⟨i-3040, by omega⟩
    simpa only [show 3040+(i-3040)=i by omega] using p
  omega

#print axioms block05

end W51.RightCollar
