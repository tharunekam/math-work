import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem rowBlock100 : block 12800 128 = true := by decide +kernel

theorem rowBlock101 : block 12928 128 = true := by decide +kernel

theorem rowBlock102 : block 13056 128 = true := by decide +kernel

theorem rowBlock103 : block 13184 128 = true := by decide +kernel

end FourTermInterval.Rank15
