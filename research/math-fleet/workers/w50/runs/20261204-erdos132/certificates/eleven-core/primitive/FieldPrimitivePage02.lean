import FieldPrimitive
import FieldReparamData
import FieldSpokePage2

namespace Erdos132.FieldReparam.PrimitiveData
set_option maxRecDepth 90000

def p5377_0 : Primitive := ⟨[1,-4,1],1,1⟩
theorem primitive_5377_0 : (p5377_0).check Data.r5377_0=true := by decide +kernel
theorem matches_5377_0 : matches Data.r5377_0 Erdos132.FieldSpoke.Data.r5377_0=true := by decide +kernel
#print axioms primitive_5377_0
#print axioms matches_5377_0

def p5378_0 : Primitive := ⟨[1,-4,1],1,1⟩
theorem primitive_5378_0 : (p5378_0).check Data.r5378_0=true := by decide +kernel
theorem matches_5378_0 : matches Data.r5378_0 Erdos132.FieldSpoke.Data.r5378_0=true := by decide +kernel
#print axioms primitive_5378_0
#print axioms matches_5378_0

def p5379_0 : Primitive := ⟨[1,-3,1],1,1⟩
theorem primitive_5379_0 : (p5379_0).check Data.r5379_0=true := by decide +kernel
theorem matches_5379_0 : matches Data.r5379_0 Erdos132.FieldSpoke.Data.r5379_0=true := by decide +kernel
#print axioms primitive_5379_0
#print axioms matches_5379_0

def p5380_0 : Primitive := ⟨[3,-5,1],1,1⟩
theorem primitive_5380_0 : (p5380_0).check Data.r5380_0=true := by decide +kernel
theorem matches_5380_0 : matches Data.r5380_0 Erdos132.FieldSpoke.Data.r5380_0=true := by decide +kernel
#print axioms primitive_5380_0
#print axioms matches_5380_0

def p5381_0 : Primitive := ⟨[-1,-3,1],1,1⟩
theorem primitive_5381_0 : (p5381_0).check Data.r5381_0=true := by decide +kernel
theorem matches_5381_0 : matches Data.r5381_0 Erdos132.FieldSpoke.Data.r5381_0=true := by decide +kernel
#print axioms primitive_5381_0
#print axioms matches_5381_0

def p5382_0 : Primitive := ⟨[2,-6,1],1,1⟩
theorem primitive_5382_0 : (p5382_0).check Data.r5382_0=true := by decide +kernel
theorem matches_5382_0 : matches Data.r5382_0 Erdos132.FieldSpoke.Data.r5382_0=true := by decide +kernel
#print axioms primitive_5382_0
#print axioms matches_5382_0

def p5383_0 : Primitive := ⟨[-3,7],7,7⟩
theorem primitive_5383_0 : (p5383_0).check Data.r5383_0=true := by decide +kernel
theorem matches_5383_0 : matches Data.r5383_0 Erdos132.FieldSpoke.Data.r5383_0=true := by decide +kernel
#print axioms primitive_5383_0
#print axioms matches_5383_0

def p5384_0 : Primitive := ⟨[-7,3],3,3⟩
theorem primitive_5384_0 : (p5384_0).check Data.r5384_0=true := by decide +kernel
theorem matches_5384_0 : matches Data.r5384_0 Erdos132.FieldSpoke.Data.r5384_0=true := by decide +kernel
#print axioms primitive_5384_0
#print axioms matches_5384_0

end Erdos132.FieldReparam.PrimitiveData
