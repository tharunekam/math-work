import W51RightCollarTable

namespace W51.RightCollar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3584 : ∀ k : Fin 32, Checked collarTable (3584+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3616 : ∀ k : Fin 32, Checked collarTable (3616+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3648 : ∀ k : Fin 32, Checked collarTable (3648+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3680 : ∀ k : Fin 32, Checked collarTable (3680+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3712 : ∀ k : Fin 32, Checked collarTable (3712+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3744 : ∀ k : Fin 32, Checked collarTable (3744+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3776 : ∀ k : Fin 32, Checked collarTable (3776+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3808 : ∀ k : Fin 32, Checked collarTable (3808+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3840 : ∀ k : Fin 32, Checked collarTable (3840+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3872 : ∀ k : Fin 32, Checked collarTable (3872+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3904 : ∀ k : Fin 32, Checked collarTable (3904+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3936 : ∀ k : Fin 32, Checked collarTable (3936+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_3968 : ∀ k : Fin 32, Checked collarTable (3968+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4000 : ∀ k : Fin 32, Checked collarTable (4000+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4032 : ∀ k : Fin 32, Checked collarTable (4032+k.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page_4064 : ∀ k : Fin 32, Checked collarTable (4064+k.val) := by
  decide +kernel

theorem block07 (i : Nat) (lo : 3584 ≤ i) (hi : i < 4096) :
    Checked collarTable i := by
  by_cases h3584 : i < 3616
  · have p := page_3584 ⟨i-3584, by omega⟩
    simpa only [show 3584+(i-3584)=i by omega] using p
  by_cases h3616 : i < 3648
  · have p := page_3616 ⟨i-3616, by omega⟩
    simpa only [show 3616+(i-3616)=i by omega] using p
  by_cases h3648 : i < 3680
  · have p := page_3648 ⟨i-3648, by omega⟩
    simpa only [show 3648+(i-3648)=i by omega] using p
  by_cases h3680 : i < 3712
  · have p := page_3680 ⟨i-3680, by omega⟩
    simpa only [show 3680+(i-3680)=i by omega] using p
  by_cases h3712 : i < 3744
  · have p := page_3712 ⟨i-3712, by omega⟩
    simpa only [show 3712+(i-3712)=i by omega] using p
  by_cases h3744 : i < 3776
  · have p := page_3744 ⟨i-3744, by omega⟩
    simpa only [show 3744+(i-3744)=i by omega] using p
  by_cases h3776 : i < 3808
  · have p := page_3776 ⟨i-3776, by omega⟩
    simpa only [show 3776+(i-3776)=i by omega] using p
  by_cases h3808 : i < 3840
  · have p := page_3808 ⟨i-3808, by omega⟩
    simpa only [show 3808+(i-3808)=i by omega] using p
  by_cases h3840 : i < 3872
  · have p := page_3840 ⟨i-3840, by omega⟩
    simpa only [show 3840+(i-3840)=i by omega] using p
  by_cases h3872 : i < 3904
  · have p := page_3872 ⟨i-3872, by omega⟩
    simpa only [show 3872+(i-3872)=i by omega] using p
  by_cases h3904 : i < 3936
  · have p := page_3904 ⟨i-3904, by omega⟩
    simpa only [show 3904+(i-3904)=i by omega] using p
  by_cases h3936 : i < 3968
  · have p := page_3936 ⟨i-3936, by omega⟩
    simpa only [show 3936+(i-3936)=i by omega] using p
  by_cases h3968 : i < 4000
  · have p := page_3968 ⟨i-3968, by omega⟩
    simpa only [show 3968+(i-3968)=i by omega] using p
  by_cases h4000 : i < 4032
  · have p := page_4000 ⟨i-4000, by omega⟩
    simpa only [show 4000+(i-4000)=i by omega] using p
  by_cases h4032 : i < 4064
  · have p := page_4032 ⟨i-4032, by omega⟩
    simpa only [show 4032+(i-4032)=i by omega] using p
  by_cases h4064 : i < 4096
  · have p := page_4064 ⟨i-4064, by omega⟩
    simpa only [show 4064+(i-4064)=i by omega] using p
  omega

#print axioms block07

end W51.RightCollar
