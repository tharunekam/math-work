import Row6PilotChildren

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Row6.CompositionPilot

theorem cert_011_ok : check pilotParams cert_011 [] 2 26 25 7 = true := by
  rw [cert_011]
  apply branch_of_children
  · decide +kernel
  · change check pilotParams cert_008 [7] 2 208 175 8 = true
    exact cert_008_ok
  · change check pilotParams cert_010 [] 2 26 25 8 = true
    exact cert_010_ok

end Row6.CompositionPilot

#print axioms Row6.CompositionPilot.cert_011_ok
#print Row6.CompositionPilot.cert_011_ok
