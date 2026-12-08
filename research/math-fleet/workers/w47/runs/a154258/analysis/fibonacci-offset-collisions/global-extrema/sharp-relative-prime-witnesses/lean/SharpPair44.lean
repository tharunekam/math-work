import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_44 : TruePair 6100080207560942653 37210978538676753199461369212683343699 93 2 90 47 491974210728665290 12200160415121876739 16 := by
  refine ⟨p6100080207560942653,p37210978538676753199461369212683343699,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_44
end A154258.SharpPrimes
