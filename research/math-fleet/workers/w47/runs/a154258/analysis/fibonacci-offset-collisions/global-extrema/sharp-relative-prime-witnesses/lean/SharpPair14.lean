import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_14 : TruePair 1762451 3106233385271 30 17 33 2 142130 3524579 4 := by
  refine ⟨p1762451,p3106233385271,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_14
end A154258.SharpPrimes
