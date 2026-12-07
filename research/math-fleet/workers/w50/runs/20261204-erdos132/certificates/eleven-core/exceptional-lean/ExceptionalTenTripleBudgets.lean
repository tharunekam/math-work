import FieldExceptionalNineBudget
namespace Erdos132.FieldTables.Exceptional
open Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def terminal0 : Diagram := ⟨6,10034268606976,[135817,49745,38986],292⟩
theorem terminal0_hits : (List.range 5).map (hit terminal0)=[6,18,6,0,6] := by decide +kernel
theorem terminal0_bad : impossibleNine terminal0=true := by decide +kernel
#print axioms terminal0_hits
#print axioms terminal0_bad

def terminal1 : Diagram := ⟨6,10034134122560,[34952,6224,131713],272⟩
theorem terminal1_hits : (List.range 5).map (hit terminal1)=[16,9,7,0,4] := by decide +kernel
theorem terminal1_bad : impossibleNine terminal1=true := by decide +kernel
#print axioms terminal1_hits
#print axioms terminal1_bad

def terminal2 : Diagram := ⟨6,10034134122560,[34952,6224,16913],160⟩
theorem terminal2_hits : (List.range 5).map (hit terminal2)=[16,9,7,0,4] := by decide +kernel
theorem terminal2_bad : impossibleNine terminal2=true := by decide +kernel
#print axioms terminal2_hits
#print axioms terminal2_bad

def terminal3 : Diagram := ⟨6,10034134122560,[34952,131713,135234],34⟩
theorem terminal3_hits : (List.range 5).map (hit terminal3)=[16,9,7,0,4] := by decide +kernel
theorem terminal3_bad : impossibleNine terminal3=true := by decide +kernel
#print axioms terminal3_hits
#print axioms terminal3_bad

def terminal4 : Diagram := ⟨6,10034134122560,[34952,16913,135234],292⟩
theorem terminal4_hits : (List.range 5).map (hit terminal4)=[15,9,6,0,6] := by decide +kernel
theorem terminal4_bad : impossibleNine terminal4=true := by decide +kernel
#print axioms terminal4_hits
#print axioms terminal4_bad

def terminal5 : Diagram := ⟨6,10034134122560,[6224,131713,49162],292⟩
theorem terminal5_hits : (List.range 5).map (hit terminal5)=[15,9,6,0,6] := by decide +kernel
theorem terminal5_bad : impossibleNine terminal5=true := by decide +kernel
#print axioms terminal5_hits
#print axioms terminal5_bad

def terminal6 : Diagram := ⟨6,10034134122560,[6224,16913,49162],34⟩
theorem terminal6_hits : (List.range 5).map (hit terminal6)=[16,9,7,0,4] := by decide +kernel
theorem terminal6_bad : impossibleNine terminal6=true := by decide +kernel
#print axioms terminal6_hits
#print axioms terminal6_bad

def terminal7 : Diagram := ⟨6,10034134122560,[131713,135234,49162],160⟩
theorem terminal7_hits : (List.range 5).map (hit terminal7)=[16,9,7,0,4] := by decide +kernel
theorem terminal7_bad : impossibleNine terminal7=true := by decide +kernel
#print axioms terminal7_hits
#print axioms terminal7_bad

def terminal8 : Diagram := ⟨6,10034134122560,[16913,135234,49162],132⟩
theorem terminal8_hits : (List.range 5).map (hit terminal8)=[16,9,7,0,4] := by decide +kernel
theorem terminal8_bad : impossibleNine terminal8=true := by decide +kernel
#print axioms terminal8_hits
#print axioms terminal8_bad

def terminal9 : Diagram := ⟨6,5028637848640,[10010,99491,78036],292⟩
theorem terminal9_hits : (List.range 5).map (hit terminal9)=[6,6,9,9,6] := by decide +kernel
theorem terminal9_bad : impossibleNine terminal9=true := by decide +kernel
#print axioms terminal9_hits
#print axioms terminal9_bad

end Erdos132.FieldTables.Exceptional
