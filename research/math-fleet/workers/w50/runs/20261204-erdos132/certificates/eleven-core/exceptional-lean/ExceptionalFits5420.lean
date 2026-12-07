import FieldExceptionalLeaves
namespace Erdos132.FieldTables.Exceptional.Leaves.Data
open Erdos132.FieldTables.Exceptional.Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def d143 : Diagram := ⟨6,5577283478600,[32],0⟩
def s143 : Leaf := ⟨5,4,157848648,24882,2114⟩
theorem fit143 : Fits d143 s143 := by decide +kernel
#print axioms fit143

def d144 : Diagram := ⟨6,5577283478600,[71809],0⟩
def s144 : Leaf := ⟨5,4,458036872,66147,84⟩
theorem fit144 : Fits d144 s144 := by decide +kernel
#print axioms fit144

def d145 : Diagram := ⟨6,5577283478600,[42241],0⟩
def s145 : Leaf := ⟨5,4,458036872,66402,84⟩
theorem fit145 : Fits d145 s145 := by decide +kernel
#print axioms fit145

def d146 : Diagram := ⟨6,5577283478600,[136258],0⟩
def s146 : Leaf := ⟨5,4,458036872,73829,84⟩
theorem fit146 : Fits d146 s146 := by decide +kernel
#print axioms fit146

def d147 : Diagram := ⟨6,5577283478600,[49794],0⟩
def s147 : Leaf := ⟨5,4,308843592,91168,2065⟩
theorem fit147 : Fits d147 s147 := by decide +kernel
#print axioms fit147

def d148 : Diagram := ⟨6,5577283478600,[112355],0⟩
def s148 : Leaf := ⟨5,5,594092616,204897,8900⟩
theorem fit148 : Fits d148 s148 := by decide +kernel
#print axioms fit148

def d149 : Diagram := ⟨6,5577283478600,[74308],0⟩
def s149 : Leaf := ⟨5,4,308843592,78432,1036⟩
theorem fit149 : Fits d149 s149 := by decide +kernel
#print axioms fit149

end Erdos132.FieldTables.Exceptional.Leaves.Data
