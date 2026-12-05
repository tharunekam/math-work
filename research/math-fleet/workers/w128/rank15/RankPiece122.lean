import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem rowBlock200 : block 25600 128 = true := by decide +kernel

theorem rowBlock201 : block 25728 128 = true := by decide +kernel

theorem rowBlock202 : block 25856 128 = true := by decide +kernel

theorem rowBlock203 : block 25984 128 = true := by decide +kernel

end FourTermInterval.Rank15
