import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem rowBlock128 : block 16384 128 = true := by decide +kernel

theorem rowBlock129 : block 16512 128 = true := by decide +kernel

theorem rowBlock130 : block 16640 128 = true := by decide +kernel

theorem rowBlock131 : block 16768 128 = true := by decide +kernel

end FourTermInterval.Rank15
