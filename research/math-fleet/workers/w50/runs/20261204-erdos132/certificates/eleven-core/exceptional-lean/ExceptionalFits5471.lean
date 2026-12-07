import FieldExceptionalLeaves
namespace Erdos132.FieldTables.Exceptional.Leaves.Data
open Erdos132.FieldTables.Exceptional.Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def d433 : Diagram := ⟨7,2450319936653099008,[1118336],0⟩
def s433 : Leaf := ⟨5,4,306787392,5986,2058⟩
theorem fit433 : Fits d433 s433 := by decide +kernel
#print axioms fit433

def d434 : Diagram := ⟨7,2450319936653099008,[656000],0⟩
def s434 : Leaf := ⟨5,4,306787392,5970,2058⟩
theorem fit434 : Fits d434 s434 := by decide +kernel
#print axioms fit434

def d435 : Diagram := ⟨7,2450319936653099008,[590088],0⟩
def s435 : Leaf := ⟨5,4,306787392,14113,2065⟩
theorem fit435 : Fits d435 s435 := by decide +kernel
#print axioms fit435

def d436 : Diagram := ⟨7,2450319936653099008,[279568],0⟩
def s436 : Leaf := ⟨5,4,306787392,10049,2058⟩
theorem fit436 : Fits d436 s436 := by decide +kernel
#print axioms fit436

def d437 : Diagram := ⟨7,2450319936653099008,[43024],0⟩
def s437 : Leaf := ⟨5,4,306787392,10033,2058⟩
theorem fit437 : Fits d437 s437 := by decide +kernel
#print axioms fit437

def d438 : Diagram := ⟨7,2450319936653099008,[9312],0⟩
def s438 : Leaf := ⟨5,4,460134024,12913,140⟩
theorem fit438 : Fits d438 s438 := by decide +kernel
#print axioms fit438

def d439 : Diagram := ⟨7,2450319936653099008,[4],0⟩
def s439 : Leaf := ⟨5,4,441001096,459553,2065⟩
theorem fit439 : Fits d439 s439 := by decide +kernel
#print axioms fit439

def d440 : Diagram := ⟨7,2450319936653099008,[599188],0⟩
def s440 : Leaf := ⟨5,4,174662216,205168,644⟩
theorem fit440 : Fits d440 s440 := by decide +kernel
#print axioms fit440

end Erdos132.FieldTables.Exceptional.Leaves.Data
