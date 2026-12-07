import W51CombTable

namespace W51.CanonicalComb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page0 : ∀ k : Fin 32, Checked record (0+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page32 : ∀ k : Fin 32, Checked record (32+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page64 : ∀ k : Fin 32, Checked record (64+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page96 : ∀ k : Fin 32, Checked record (96+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page128 : ∀ k : Fin 32, Checked record (128+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page160 : ∀ k : Fin 32, Checked record (160+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page192 : ∀ k : Fin 32, Checked record (192+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page224 : ∀ k : Fin 32, Checked record (224+k.val) := by decide +kernel

theorem part0 (i : Nat) (lo : 0≤i) (hi : i<256) : Checked record i := by
  by_cases h0 : i<32
  · have s := page0 ⟨i-0,by omega⟩
    simpa only [show 0+(i-0)=i by omega] using s
  by_cases h32 : i<64
  · have s := page32 ⟨i-32,by omega⟩
    simpa only [show 32+(i-32)=i by omega] using s
  by_cases h64 : i<96
  · have s := page64 ⟨i-64,by omega⟩
    simpa only [show 64+(i-64)=i by omega] using s
  by_cases h96 : i<128
  · have s := page96 ⟨i-96,by omega⟩
    simpa only [show 96+(i-96)=i by omega] using s
  by_cases h128 : i<160
  · have s := page128 ⟨i-128,by omega⟩
    simpa only [show 128+(i-128)=i by omega] using s
  by_cases h160 : i<192
  · have s := page160 ⟨i-160,by omega⟩
    simpa only [show 160+(i-160)=i by omega] using s
  by_cases h192 : i<224
  · have s := page192 ⟨i-192,by omega⟩
    simpa only [show 192+(i-192)=i by omega] using s
  by_cases h224 : i<256
  · have s := page224 ⟨i-224,by omega⟩
    simpa only [show 224+(i-224)=i by omega] using s
  omega

#print axioms part0
end W51.CanonicalComb
