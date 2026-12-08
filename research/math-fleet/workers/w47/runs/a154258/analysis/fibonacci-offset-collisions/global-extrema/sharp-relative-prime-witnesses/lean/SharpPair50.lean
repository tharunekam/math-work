import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_50 : TruePair 1964206882303435595113 3858108676488182492421355081545610795032143 102 53 105 2 158414167969674450626 3928413764606871165731 19 := by
  refine ⟨p1964206882303435595113,p3858108676488182492421355081545610795032143,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_50
end A154258.SharpPrimes
