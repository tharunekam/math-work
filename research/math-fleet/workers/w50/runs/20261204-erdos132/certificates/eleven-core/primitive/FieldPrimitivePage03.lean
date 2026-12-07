import FieldPrimitive
import FieldReparamData
import FieldSpokePage3

namespace Erdos132.FieldReparam.PrimitiveData
set_option maxRecDepth 90000

def p5385_0 : Primitive := ⟨[-3,7],7,7⟩
theorem primitive_5385_0 : (p5385_0).check Data.r5385_0=true := by decide +kernel
theorem matches_5385_0 : matches Data.r5385_0 Erdos132.FieldSpoke.Data.r5385_0=true := by decide +kernel
#print axioms primitive_5385_0
#print axioms matches_5385_0

def p5386_0 : Primitive := ⟨[1,-8,4],4,4⟩
theorem primitive_5386_0 : (p5386_0).check Data.r5386_0=true := by decide +kernel
theorem matches_5386_0 : matches Data.r5386_0 Erdos132.FieldSpoke.Data.r5386_0=true := by decide +kernel
#print axioms primitive_5386_0
#print axioms matches_5386_0

def p5387_0 : Primitive := ⟨[-7,4],4,4⟩
theorem primitive_5387_0 : (p5387_0).check Data.r5387_0=true := by decide +kernel
theorem matches_5387_0 : matches Data.r5387_0 Erdos132.FieldSpoke.Data.r5387_0=true := by decide +kernel
#print axioms primitive_5387_0
#print axioms matches_5387_0

def p5388_0 : Primitive := ⟨[2,-6,1],1,1⟩
theorem primitive_5388_0 : (p5388_0).check Data.r5388_0=true := by decide +kernel
theorem matches_5388_0 : matches Data.r5388_0 Erdos132.FieldSpoke.Data.r5388_0=true := by decide +kernel
#print axioms primitive_5388_0
#print axioms matches_5388_0

def p5389_0 : Primitive := ⟨[1,-16,20,-8,1],1,1⟩
theorem primitive_5389_0 : (p5389_0).check Data.r5389_0=true := by decide +kernel
theorem matches_5389_0 : matches Data.r5389_0 Erdos132.FieldSpoke.Data.r5389_0=true := by decide +kernel
#print axioms primitive_5389_0
#print axioms matches_5389_0

def p5390_0 : Primitive := ⟨[-2,5],5,5⟩
theorem primitive_5390_0 : (p5390_0).check Data.r5390_0=true := by decide +kernel
theorem matches_5390_0 : matches Data.r5390_0 Erdos132.FieldSpoke.Data.r5390_0=true := by decide +kernel
#print axioms primitive_5390_0
#print axioms matches_5390_0

def p5391_0 : Primitive := ⟨[1,-6,2],2,2⟩
theorem primitive_5391_0 : (p5391_0).check Data.r5391_0=true := by decide +kernel
theorem matches_5391_0 : matches Data.r5391_0 Erdos132.FieldSpoke.Data.r5391_0=true := by decide +kernel
#print axioms primitive_5391_0
#print axioms matches_5391_0

def p5392_0 : Primitive := ⟨[-1,9,-6,1],1,3⟩
theorem primitive_5392_0 : (p5392_0).check Data.r5392_0=true := by decide +kernel
theorem matches_5392_0 : matches Data.r5392_0 Erdos132.FieldSpoke.Data.r5392_0=true := by decide +kernel
#print axioms primitive_5392_0
#print axioms matches_5392_0

end Erdos132.FieldReparam.PrimitiveData
