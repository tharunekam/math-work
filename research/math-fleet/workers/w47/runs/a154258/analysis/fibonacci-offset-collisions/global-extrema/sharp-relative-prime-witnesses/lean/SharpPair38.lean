import SharpTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem near_38 : TruePair 18944531186578241 358895261879235574383497058881519 78 41 81 2 1527884955772562 37889062373143907 14 := by
  refine ⟨p18944531186578241,p358895261879235574383497058881519,nonaxis_of_table (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

#print axioms near_38
end A154258.SharpPrimes
