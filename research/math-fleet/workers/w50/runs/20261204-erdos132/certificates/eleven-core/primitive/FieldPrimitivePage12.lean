import FieldPrimitive
import FieldReparamData
import FieldSpokePage12

namespace Erdos132.FieldReparam.PrimitiveData
set_option maxRecDepth 90000

def p5459_0 : Primitive := ⟨[13,-10,1],1,2⟩
theorem primitive_5459_0 : (p5459_0).check Data.r5459_0=true := by decide +kernel
theorem matches_5459_0 : matches Data.r5459_0 Erdos132.FieldSpoke.Data.r5459_0=true := by decide +kernel
#print axioms primitive_5459_0
#print axioms matches_5459_0

def p5459_1 : Primitive := ⟨[4,-8,1],1,2⟩
theorem primitive_5459_1 : (p5459_1).check Data.r5459_1=true := by decide +kernel
theorem matches_5459_1 : matches Data.r5459_1 Erdos132.FieldSpoke.Data.r5459_1=true := by decide +kernel
#print axioms primitive_5459_1
#print axioms matches_5459_1

def p5460_0 : Primitive := ⟨[-1,3],3,3⟩
theorem primitive_5460_0 : (p5460_0).check Data.r5460_0=true := by decide +kernel
theorem matches_5460_0 : matches Data.r5460_0 Erdos132.FieldSpoke.Data.r5460_0=true := by decide +kernel
#print axioms primitive_5460_0
#print axioms matches_5460_0

def p5461_0 : Primitive := ⟨[1,-8,4],4,4⟩
theorem primitive_5461_0 : (p5461_0).check Data.r5461_0=true := by decide +kernel
theorem matches_5461_0 : matches Data.r5461_0 Erdos132.FieldSpoke.Data.r5461_0=true := by decide +kernel
#print axioms primitive_5461_0
#print axioms matches_5461_0

def p5462_0 : Primitive := ⟨[4,-8,1],1,2⟩
theorem primitive_5462_0 : (p5462_0).check Data.r5462_0=true := by decide +kernel
theorem matches_5462_0 : matches Data.r5462_0 Erdos132.FieldSpoke.Data.r5462_0=true := by decide +kernel
#print axioms primitive_5462_0
#print axioms matches_5462_0

def p5463_0 : Primitive := ⟨[-1,4],4,8⟩
theorem primitive_5463_0 : (p5463_0).check Data.r5463_0=true := by decide +kernel
theorem matches_5463_0 : matches Data.r5463_0 Erdos132.FieldSpoke.Data.r5463_0=true := by decide +kernel
#print axioms primitive_5463_0
#print axioms matches_5463_0

def p5464_0 : Primitive := ⟨[1,-5,3],3,3⟩
theorem primitive_5464_0 : (p5464_0).check Data.r5464_0=true := by decide +kernel
theorem matches_5464_0 : matches Data.r5464_0 Erdos132.FieldSpoke.Data.r5464_0=true := by decide +kernel
#print axioms primitive_5464_0
#print axioms matches_5464_0

def p5465_0 : Primitive := ⟨[-5,4],4,4⟩
theorem primitive_5465_0 : (p5465_0).check Data.r5465_0=true := by decide +kernel
theorem matches_5465_0 : matches Data.r5465_0 Erdos132.FieldSpoke.Data.r5465_0=true := by decide +kernel
#print axioms primitive_5465_0
#print axioms matches_5465_0

end Erdos132.FieldReparam.PrimitiveData
