import PureNumericDefault
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem chunkTwoCed9 : WitegNumericInstructions.verify .ordinary [12097,12721] [0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28] = true := by decide +kernel
#print axioms chunkTwoCed9
