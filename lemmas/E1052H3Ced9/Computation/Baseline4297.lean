import PureNumericDefault
open WitegForest WitegNumericInstructions
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem baseline4297 : test .ordinary 4297 0x1e0031befb5ddb75f560ebd7fdff756dbb47df57df56d1b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel
#print axioms baseline4297
