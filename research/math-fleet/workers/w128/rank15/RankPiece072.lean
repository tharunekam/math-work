import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem rowBlock120 : block 15360 128 = true := by decide +kernel

theorem rowBlock121 : block 15488 128 = true := by decide +kernel

theorem rowBlock122 : block 15616 128 = true := by decide +kernel

theorem rowBlock123 : block 15744 128 = true := by decide +kernel

end FourTermInterval.Rank15
