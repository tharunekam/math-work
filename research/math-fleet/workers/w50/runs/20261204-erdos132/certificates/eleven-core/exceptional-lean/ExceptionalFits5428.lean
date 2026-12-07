import FieldExceptionalLeaves
namespace Erdos132.FieldTables.Exceptional.Leaves.Data
open Erdos132.FieldTables.Exceptional.Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def d150 : Diagram := ⟨6,14295990084680,[111776],0⟩
def s150 : Leaf := ⟨5,4,459871368,143457,644⟩
theorem fit150 : Fits d150 s150 := by decide +kernel
#print axioms fit150

def d151 : Diagram := ⟨6,14295990084680,[67665],0⟩
def s151 : Leaf := ⟨5,4,460169280,132657,770⟩
theorem fit151 : Fits d151 s151 := by decide +kernel
#print axioms fit151

def d152 : Diagram := ⟨6,14295990084680,[8977],0⟩
def s152 : Leaf := ⟨5,4,460169280,198177,770⟩
theorem fit152 : Fits d152 s152 := by decide +kernel
#print axioms fit152

def d153 : Diagram := ⟨6,14295990084680,[144410],0⟩
def s153 : Leaf := ⟨5,4,460169280,267856,1794⟩
theorem fit153 : Fits d153 s153 := by decide +kernel
#print axioms fit153

def d154 : Diagram := ⟨6,14295990084680,[114842],0⟩
def s154 : Leaf := ⟨5,4,460169280,333376,1794⟩
theorem fit154 : Fits d154 s154 := by decide +kernel
#print axioms fit154

def d155 : Diagram := ⟨6,14295990084680,[74308],0⟩
def s155 : Leaf := ⟨5,4,459871368,282976,1668⟩
theorem fit155 : Fits d155 s155 := by decide +kernel
#print axioms fit155

end Erdos132.FieldTables.Exceptional.Leaves.Data
