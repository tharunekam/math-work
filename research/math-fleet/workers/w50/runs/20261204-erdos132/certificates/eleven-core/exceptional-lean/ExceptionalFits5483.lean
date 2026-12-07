import FieldExceptionalLeaves
namespace Erdos132.FieldTables.Exceptional.Leaves.Data
open Erdos132.FieldTables.Exceptional.Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def d441 : Diagram := ⟨7,1157461476332840000,[70920],0⟩
def s441 : Leaf := ⟨5,4,443356808,4978,84⟩
theorem fit441 : Fits d441 s441 := by decide +kernel
#print axioms fit441

def d442 : Diagram := ⟨7,1157461476332840000,[565344],0⟩
def s442 : Leaf := ⟨5,4,308618312,28978,2058⟩
theorem fit442 : Fits d442 s442 := by decide +kernel
#print axioms fit442

def d443 : Diagram := ⟨7,1157461476332840000,[530561],0⟩
def s443 : Leaf := ⟨5,4,443356808,66163,84⟩
theorem fit443 : Fits d443 s443 := by decide +kernel
#print axioms fit443

def d444 : Diagram := ⟨7,1157461476332840000,[1082385],0⟩
def s444 : Leaf := ⟨5,4,443356808,131446,84⟩
theorem fit444 : Fits d444 s444 := by decide +kernel
#print axioms fit444

def d445 : Diagram := ⟨7,1157461476332840000,[393354],0⟩
def s445 : Leaf := ⟨5,4,443356808,200821,84⟩
theorem fit445 : Fits d445 s445 := by decide +kernel
#print axioms fit445

def d446 : Diagram := ⟨7,1157461476332840000,[16978],0⟩
def s446 : Leaf := ⟨5,4,308618312,29717,2177⟩
theorem fit446 : Fits d446 s446 := by decide +kernel
#print axioms fit446

def d447 : Diagram := ⟨7,1157461476332840000,[336388],0⟩
def s447 : Leaf := ⟨5,4,308618312,94243,2058⟩
theorem fit447 : Fits d447 s447 := by decide +kernel
#print axioms fit447

end Erdos132.FieldTables.Exceptional.Leaves.Data
