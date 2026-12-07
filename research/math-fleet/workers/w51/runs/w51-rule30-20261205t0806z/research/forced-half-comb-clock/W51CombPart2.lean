import W51CombTable

namespace W51.CanonicalComb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page512 : ∀ k : Fin 32, Checked record (512+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page544 : ∀ k : Fin 32, Checked record (544+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page576 : ∀ k : Fin 32, Checked record (576+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page608 : ∀ k : Fin 32, Checked record (608+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page640 : ∀ k : Fin 32, Checked record (640+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page672 : ∀ k : Fin 32, Checked record (672+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page704 : ∀ k : Fin 32, Checked record (704+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page736 : ∀ k : Fin 32, Checked record (736+k.val) := by decide +kernel

theorem part2 (i : Nat) (lo : 512≤i) (hi : i<768) : Checked record i := by
  by_cases h512 : i<544
  · have s := page512 ⟨i-512,by omega⟩
    simpa only [show 512+(i-512)=i by omega] using s
  by_cases h544 : i<576
  · have s := page544 ⟨i-544,by omega⟩
    simpa only [show 544+(i-544)=i by omega] using s
  by_cases h576 : i<608
  · have s := page576 ⟨i-576,by omega⟩
    simpa only [show 576+(i-576)=i by omega] using s
  by_cases h608 : i<640
  · have s := page608 ⟨i-608,by omega⟩
    simpa only [show 608+(i-608)=i by omega] using s
  by_cases h640 : i<672
  · have s := page640 ⟨i-640,by omega⟩
    simpa only [show 640+(i-640)=i by omega] using s
  by_cases h672 : i<704
  · have s := page672 ⟨i-672,by omega⟩
    simpa only [show 672+(i-672)=i by omega] using s
  by_cases h704 : i<736
  · have s := page704 ⟨i-704,by omega⟩
    simpa only [show 704+(i-704)=i by omega] using s
  by_cases h736 : i<768
  · have s := page736 ⟨i-736,by omega⟩
    simpa only [show 736+(i-736)=i by omega] using s
  omega

#print axioms part2
end W51.CanonicalComb
