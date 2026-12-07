import W51CombTable

namespace W51.CanonicalComb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page768 : ∀ k : Fin 32, Checked record (768+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page800 : ∀ k : Fin 32, Checked record (800+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page832 : ∀ k : Fin 32, Checked record (832+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page864 : ∀ k : Fin 32, Checked record (864+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page896 : ∀ k : Fin 32, Checked record (896+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page928 : ∀ k : Fin 32, Checked record (928+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page960 : ∀ k : Fin 32, Checked record (960+k.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem page992 : ∀ k : Fin 32, Checked record (992+k.val) := by decide +kernel

theorem part3 (i : Nat) (lo : 768≤i) (hi : i<1024) : Checked record i := by
  by_cases h768 : i<800
  · have s := page768 ⟨i-768,by omega⟩
    simpa only [show 768+(i-768)=i by omega] using s
  by_cases h800 : i<832
  · have s := page800 ⟨i-800,by omega⟩
    simpa only [show 800+(i-800)=i by omega] using s
  by_cases h832 : i<864
  · have s := page832 ⟨i-832,by omega⟩
    simpa only [show 832+(i-832)=i by omega] using s
  by_cases h864 : i<896
  · have s := page864 ⟨i-864,by omega⟩
    simpa only [show 864+(i-864)=i by omega] using s
  by_cases h896 : i<928
  · have s := page896 ⟨i-896,by omega⟩
    simpa only [show 896+(i-896)=i by omega] using s
  by_cases h928 : i<960
  · have s := page928 ⟨i-928,by omega⟩
    simpa only [show 928+(i-928)=i by omega] using s
  by_cases h960 : i<992
  · have s := page960 ⟨i-960,by omega⟩
    simpa only [show 960+(i-960)=i by omega] using s
  by_cases h992 : i<1024
  · have s := page992 ⟨i-992,by omega⟩
    simpa only [show 992+(i-992)=i by omega] using s
  omega

#print axioms part3
end W51.CanonicalComb
