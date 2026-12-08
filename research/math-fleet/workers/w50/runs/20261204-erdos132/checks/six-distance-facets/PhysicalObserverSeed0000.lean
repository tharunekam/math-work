import PhysicalObserverSeedCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverPatterns.Cases
open Erdos132.ObserverPatterns

def m0000 : Model := ⟨5044955181297471488,[(0,0),(10000000000,0),(5000000000,8660254038),(5000000000,-8660254038),(-5000000000,8660254038),(0,17320508076),(15000000000,-8660254038)]⟩

theorem m0000_charts : seedCharts m0000=true := by decide
end Erdos132.ObserverPatterns.Cases
#print axioms Erdos132.ObserverPatterns.Cases.m0000_charts
