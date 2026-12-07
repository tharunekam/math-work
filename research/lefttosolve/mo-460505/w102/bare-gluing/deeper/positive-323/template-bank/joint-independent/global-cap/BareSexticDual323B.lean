import BareSexticData323

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323
set_option maxRecDepth 32768

def weights3 : List Row := [.r0,.r2,.r2,.r3,.r4,.r5,.r5,.r6,.r6,.r7,.r8,.r8,.r9,.r9,.r10,.r11,.r11,.r12,.r13,.r13,.r14,.r14,.r15,.r17,.r17,.r20,.r20,.r21,.r21,.r22,.r22,.r23,.r23,.r24,.r24,.r25]
theorem certificate3 : Certificate weights3 .d := by
  constructor
  · rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · funext i
    cases i <;> rfl

end W102.Sextic323

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323
set_option maxRecDepth 32768

def weights4 : List Row := [.r0,.r1,.r2,.r2,.r3,.r4,.r4,.r5,.r5,.r7,.r7,.r8,.r8,.r10,.r10,.r11,.r12,.r13,.r14,.r14,.r15,.r16,.r17,.r18,.r21,.r22,.r23,.r24,.r25,.r25]
theorem certificate4 : Certificate weights4 .e := by
  constructor
  · rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · funext i
    cases i <;> rfl

end W102.Sextic323
