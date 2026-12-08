import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_32 : TruePair 58834515230863 3461500182450655071217824251 69 2 66 35 4745030099482 117669030460995 11 := by
  refine ⟨p58834515230863,p3461500182450655071217824251,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_32
end A154258.SharpPrimes
