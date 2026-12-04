import Row6PilotData
import Row6Compose

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Row6.CompositionPilot

theorem cert_000_ok : check pilotParams cert_000 [19] 1 58240 43225 20 = true := by
  decide +kernel

theorem cert_001_ok : check pilotParams cert_001 [] 2 2912 2275 28 = true := by
  decide +kernel

theorem cert_002_ok : check pilotParams cert_002 [] 2 2912 2275 20 = true := by
  rw [cert_002]
  apply advance_of_child
  · decide +kernel
  · change check pilotParams cert_001 [] 2 2912 2275 28 = true
    exact cert_001_ok

theorem cert_003_ok : check pilotParams cert_003 [] 2 2912 2275 19 = true := by
  rw [cert_003]
  apply branch_of_children
  · decide +kernel
  · change check pilotParams cert_000 [19] 1 58240 43225 20 = true
    exact cert_000_ok
  · change check pilotParams cert_002 [] 2 2912 2275 20 = true
    exact cert_002_ok

theorem cert_004_ok : check pilotParams cert_004 [] 2 2912 2275 14 = true := by
  rw [cert_004]
  apply advance_of_child
  · decide +kernel
  · change check pilotParams cert_003 [] 2 2912 2275 19 = true
    exact cert_003_ok

theorem cert_005_ok : check pilotParams cert_005 [7] 2 208 175 16 = true := by
  decide +kernel

theorem cert_006_ok : check pilotParams cert_006 [7] 2 208 175 14 = true := by
  rw [cert_006]
  apply advance_of_child
  · decide +kernel
  · change check pilotParams cert_005 [7] 2 208 175 16 = true
    exact cert_005_ok

theorem cert_007_ok : check pilotParams cert_007 [7] 2 208 175 13 = true := by
  rw [cert_007]
  apply branch_of_children
  · decide +kernel
  · change check pilotParams cert_004 [] 2 2912 2275 14 = true
    exact cert_004_ok
  · change check pilotParams cert_006 [7] 2 208 175 14 = true
    exact cert_006_ok

theorem cert_008_ok : check pilotParams cert_008 [7] 2 208 175 8 = true := by
  rw [cert_008]
  apply advance_of_child
  · decide +kernel
  · change check pilotParams cert_007 [7] 2 208 175 13 = true
    exact cert_007_ok

theorem cert_009_ok : check pilotParams cert_009 [] 2 26 25 12 = true := by
  decide +kernel

theorem cert_010_ok : check pilotParams cert_010 [] 2 26 25 8 = true := by
  rw [cert_010]
  apply advance_of_child
  · decide +kernel
  · change check pilotParams cert_009 [] 2 26 25 12 = true
    exact cert_009_ok

end Row6.CompositionPilot

#print axioms Row6.CompositionPilot.cert_000_ok
#print axioms Row6.CompositionPilot.cert_001_ok
#print axioms Row6.CompositionPilot.cert_002_ok
#print axioms Row6.CompositionPilot.cert_003_ok
#print axioms Row6.CompositionPilot.cert_004_ok
#print axioms Row6.CompositionPilot.cert_005_ok
#print axioms Row6.CompositionPilot.cert_006_ok
#print axioms Row6.CompositionPilot.cert_007_ok
#print axioms Row6.CompositionPilot.cert_008_ok
#print axioms Row6.CompositionPilot.cert_009_ok
#print axioms Row6.CompositionPilot.cert_010_ok
