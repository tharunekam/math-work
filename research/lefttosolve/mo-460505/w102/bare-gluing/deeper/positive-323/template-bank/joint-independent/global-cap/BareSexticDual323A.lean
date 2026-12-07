import BareSexticData323

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323
set_option maxRecDepth 32768

def weights0 : List Row := [.r1,.r1,.r3,.r3,.r5,.r6,.r6,.r7,.r7,.r11,.r11,.r12,.r12,.r16,.r17,.r18,.r18,.r20,.r21,.r22,.r23,.r24,.r25,.r25]
theorem certificate0 : Certificate weights0 .a := by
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

def weights1 : List Row := [.r1,.r2,.r4,.r4,.r5,.r6,.r6,.r8,.r8,.r11,.r11,.r13,.r13,.r16,.r17,.r17,.r18,.r20]
theorem certificate1 : Certificate weights1 .b := by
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

def weights2 : List Row := [.r0,.r1,.r4,.r5,.r6,.r10,.r11,.r11,.r12,.r12,.r13,.r13,.r14,.r14,.r16,.r17,.r17,.r18,.r18,.r20,.r20]
theorem certificate2 : Certificate weights2 .c := by
  constructor
  · rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · funext i
    cases i <;> rfl

end W102.Sextic323
