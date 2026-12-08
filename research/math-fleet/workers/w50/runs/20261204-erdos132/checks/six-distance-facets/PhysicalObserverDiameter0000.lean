import PhysicalObserverDiameterCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverDiameter.Cases
open Erdos132.ObserverPatterns (Model)
open Erdos132.ObserverDiameter

def d0000 : Model := ⟨5044955181297471488,[(0,0),(10000000000,0),(5000000000,8660254038),(5000000000,-8660254038),(-5000000000,8660254038),(0,17320508076),(15000000000,-8660254038)]⟩
def w0000 : Witness := ⟨(0,1,2),0,(3,3),false⟩
theorem d0000_bounded : checked d0000 w0000=true := by decide
end Erdos132.ObserverDiameter.Cases
#print axioms Erdos132.ObserverDiameter.Cases.d0000_bounded
