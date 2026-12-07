import FieldPrimitive
import FieldReparamData
import FieldSpokePage11

namespace Erdos132.FieldReparam.PrimitiveData
set_option maxRecDepth 90000

def p5451_1 : Primitive := ⟨[-1,4],4,4⟩
theorem primitive_5451_1 : (p5451_1).check Data.r5451_1=true := by decide +kernel
theorem matches_5451_1 : matches Data.r5451_1 Erdos132.FieldSpoke.Data.r5451_1=true := by decide +kernel
#print axioms primitive_5451_1
#print axioms matches_5451_1

def p5452_0 : Primitive := ⟨[-8,5],5,5⟩
theorem primitive_5452_0 : (p5452_0).check Data.r5452_0=true := by decide +kernel
theorem matches_5452_0 : matches Data.r5452_0 Erdos132.FieldSpoke.Data.r5452_0=true := by decide +kernel
#print axioms primitive_5452_0
#print axioms matches_5452_0

def p5454_0 : Primitive := ⟨[1,-7,9],9,9⟩
theorem primitive_5454_0 : (p5454_0).check Data.r5454_0=true := by decide +kernel
theorem matches_5454_0 : matches Data.r5454_0 Erdos132.FieldSpoke.Data.r5454_0=true := by decide +kernel
#print axioms primitive_5454_0
#print axioms matches_5454_0

def p5454_1 : Primitive := ⟨[-1,-4,9],9,18⟩
theorem primitive_5454_1 : (p5454_1).check Data.r5454_1=true := by decide +kernel
theorem matches_5454_1 : matches Data.r5454_1 Erdos132.FieldSpoke.Data.r5454_1=true := by decide +kernel
#print axioms primitive_5454_1
#print axioms matches_5454_1

def p5455_0 : Primitive := ⟨[1,-8,4],4,4⟩
theorem primitive_5455_0 : (p5455_0).check Data.r5455_0=true := by decide +kernel
theorem matches_5455_0 : matches Data.r5455_0 Erdos132.FieldSpoke.Data.r5455_0=true := by decide +kernel
#print axioms primitive_5455_0
#print axioms matches_5455_0

def p5456_0 : Primitive := ⟨[-4,1],1,1⟩
theorem primitive_5456_0 : (p5456_0).check Data.r5456_0=true := by decide +kernel
theorem matches_5456_0 : matches Data.r5456_0 Erdos132.FieldSpoke.Data.r5456_0=true := by decide +kernel
#print axioms primitive_5456_0
#print axioms matches_5456_0

def p5457_0 : Primitive := ⟨[8,-8,1],1,2⟩
theorem primitive_5457_0 : (p5457_0).check Data.r5457_0=true := by decide +kernel
theorem matches_5457_0 : matches Data.r5457_0 Erdos132.FieldSpoke.Data.r5457_0=true := by decide +kernel
#print axioms primitive_5457_0
#print axioms matches_5457_0

def p5458_0 : Primitive := ⟨[-1,9,-6,1],1,1⟩
theorem primitive_5458_0 : (p5458_0).check Data.r5458_0=true := by decide +kernel
theorem matches_5458_0 : matches Data.r5458_0 Erdos132.FieldSpoke.Data.r5458_0=true := by decide +kernel
#print axioms primitive_5458_0
#print axioms matches_5458_0

end Erdos132.FieldReparam.PrimitiveData
