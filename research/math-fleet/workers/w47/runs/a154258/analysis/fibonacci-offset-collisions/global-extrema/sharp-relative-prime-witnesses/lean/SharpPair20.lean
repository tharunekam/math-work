import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_20 : TruePair 567451861 322001614598128547 45 2 42 23 45765226 1134903171 6 := by
  refine ⟨p567451861,p322001614598128547,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_20
end A154258.SharpPrimes
