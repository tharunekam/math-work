import Modular
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : RecordSearch.reject RecordSearch.cap (RecordSearch.allowed.drop 22) 2 3217644767340672907899084554130 = true := by
  apply ModularSearch.sound
  decide +kernel
#print axioms checked
