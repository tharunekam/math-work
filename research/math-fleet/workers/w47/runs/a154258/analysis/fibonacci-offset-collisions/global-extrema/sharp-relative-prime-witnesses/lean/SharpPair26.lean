import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_26 : TruePair 182717648723 33385739154846887270279 54 29 57 2 14736260450 365435296163 9 := by
  refine ⟨p182717648723,p33385739154846887270279,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_26
end A154258.SharpPrimes
