import BareSexticData323

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323
set_option maxRecDepth 32768

def weights5 : List Row := [.r0,.r0,.r1,.r2,.r2,.r3,.r3,.r4,.r5,.r5,.r7,.r8,.r8,.r9,.r9,.r10,.r12,.r13,.r13,.r14,.r14,.r15,.r16,.r16,.r17,.r18,.r18,.r19,.r20,.r20,.r21,.r22,.r22,.r23,.r23,.r24,.r24,.r25,.r25,.r26,.r26,.r28,.r28,.r29,.r29]
theorem certificate5 : Certificate weights5 .f := by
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

def weights6 : List Row := [.r0,.r5,.r6,.r6,.r7,.r8,.r8,.r9,.r9,.r10,.r10,.r11,.r12,.r12,.r16,.r16,.r17,.r17,.r19,.r19,.r20,.r21,.r25,.r25,.r26,.r28,.r29]
theorem certificate6 : Certificate weights6 .g := by
  constructor
  · rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · funext i
    cases i <;> rfl

end W102.Sextic323
