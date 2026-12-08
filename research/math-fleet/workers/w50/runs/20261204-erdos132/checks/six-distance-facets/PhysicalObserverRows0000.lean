import PhysicalObserverExtensionCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverPatterns.ExtensionCases
open Erdos132.ObserverPatterns

def m0000 : Model := ⟨5044955181297471488,[(0,0),(10000000000,0),(5000000000,8660254038),(5000000000,-8660254038),(-5000000000,8660254038),(0,17320508076),(15000000000,-8660254038)]⟩
def es0000 : List Entry := [⟨626824,⟨(0,1,2),(0,1,2),false⟩⟩,⟨852560,⟨(0,1,2),(0,2,1),false⟩⟩,⟨304129,⟨(0,1,2),(1,0,0),false⟩⟩,⟨438481,⟨(0,1,2),(1,2,3),false⟩⟩,⟨1345177,⟨(0,1,2),(1,3,2),false⟩⟩,⟨1189081,⟨(0,1,2),(1,3,3),false⟩⟩,⟨1451225,⟨(0,1,2),(1,3,3),false⟩⟩,⟨1221849,⟨(0,1,2),(1,3,3),false⟩⟩,⟨1483993,⟨(0,1,2),(1,3,3),false⟩⟩,⟨111170,⟨(0,1,2),(2,0,1),false⟩⟩,⟨792074,⟨(0,1,2),(2,1,0),false⟩⟩,⟨180426,⟨(0,1,2),(2,1,3),false⟩⟩,⟨1312858,⟨(0,1,2),(2,3,1),false⟩⟩,⟨963354,⟨(0,1,2),(2,3,4),false⟩⟩,⟨1414882,⟨(0,1,2),(2,4,3),false⟩⟩,⟨640651,⟨(0,1,2),(3,1,2),false⟩⟩,⟨644747,⟨(0,1,2),(3,1,2),false⟩⟩,⟨866387,⟨(0,1,2),(3,2,1),false⟩⟩,⟨866899,⟨(0,1,2),(3,2,1),false⟩⟩]
theorem m0000_rows : rowCoverage m0000 (es0000.map Entry.word)=true := by decide
theorem m0000_cap : noCappedFive m0000 es0000=true := by decide
end Erdos132.ObserverPatterns.ExtensionCases
#print axioms Erdos132.ObserverPatterns.ExtensionCases.m0000_rows
#print axioms Erdos132.ObserverPatterns.ExtensionCases.m0000_cap
