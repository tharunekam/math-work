import FieldPrimitive
import FieldReparamData
import FieldSpokePage1

namespace Erdos132.FieldReparam.PrimitiveData
set_option maxRecDepth 90000

def p5368_0 : Primitive := ⟨[1,1],1,1⟩
theorem primitive_5368_0 : (p5368_0).check Data.r5368_0=true := by decide +kernel
theorem matches_5368_0 : matches Data.r5368_0 Erdos132.FieldSpoke.Data.r5368_0=true := by decide +kernel
#print axioms primitive_5368_0
#print axioms matches_5368_0

def p5368_1 : Primitive := ⟨[1,-3,1],1,1⟩
theorem primitive_5368_1 : (p5368_1).check Data.r5368_1=true := by decide +kernel
theorem matches_5368_1 : matches Data.r5368_1 Erdos132.FieldSpoke.Data.r5368_1=true := by decide +kernel
#print axioms primitive_5368_1
#print axioms matches_5368_1

def p5369_0 : Primitive := ⟨[-3,1],1,1⟩
theorem primitive_5369_0 : (p5369_0).check Data.r5369_0=true := by decide +kernel
theorem matches_5369_0 : matches Data.r5369_0 Erdos132.FieldSpoke.Data.r5369_0=true := by decide +kernel
#print axioms primitive_5369_0
#print axioms matches_5369_0

def p5371_0 : Primitive := ⟨[-3,1],1,1⟩
theorem primitive_5371_0 : (p5371_0).check Data.r5371_0=true := by decide +kernel
theorem matches_5371_0 : matches Data.r5371_0 Erdos132.FieldSpoke.Data.r5371_0=true := by decide +kernel
#print axioms primitive_5371_0
#print axioms matches_5371_0

def p5372_0 : Primitive := ⟨[-3,1],1,1⟩
theorem primitive_5372_0 : (p5372_0).check Data.r5372_0=true := by decide +kernel
theorem matches_5372_0 : matches Data.r5372_0 Erdos132.FieldSpoke.Data.r5372_0=true := by decide +kernel
#print axioms primitive_5372_0
#print axioms matches_5372_0

def p5374_0 : Primitive := ⟨[1,-4,1],1,1⟩
theorem primitive_5374_0 : (p5374_0).check Data.r5374_0=true := by decide +kernel
theorem matches_5374_0 : matches Data.r5374_0 Erdos132.FieldSpoke.Data.r5374_0=true := by decide +kernel
#print axioms primitive_5374_0
#print axioms matches_5374_0

def p5375_0 : Primitive := ⟨[1,-4,1],1,1⟩
theorem primitive_5375_0 : (p5375_0).check Data.r5375_0=true := by decide +kernel
theorem matches_5375_0 : matches Data.r5375_0 Erdos132.FieldSpoke.Data.r5375_0=true := by decide +kernel
#print axioms primitive_5375_0
#print axioms matches_5375_0

def p5376_0 : Primitive := ⟨[1,-4,1],1,1⟩
theorem primitive_5376_0 : (p5376_0).check Data.r5376_0=true := by decide +kernel
theorem matches_5376_0 : matches Data.r5376_0 Erdos132.FieldSpoke.Data.r5376_0=true := by decide +kernel
#print axioms primitive_5376_0
#print axioms matches_5376_0

end Erdos132.FieldReparam.PrimitiveData
