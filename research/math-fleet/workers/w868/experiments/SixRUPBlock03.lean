module
prelude
public import W868Draft.SixRUPBlock02

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step249 (a : Nat → Bool) (h : Inputs a) : r249.eval a = true :=
  rup_sound r249 [r57, r37, r75, r248, r0, r102, r99, r1] (by rfl) a (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step248 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))))))

theorem step250 (a : Nat → Bool) (h : Inputs a) : r250.eval a = true :=
  rup_sound r250 [r217, r57, r247, r233, r249, r7, r8, r103] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step249 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_nil a)))))))))

theorem step251 (a : Nat → Bool) (h : Inputs a) : r251.eval a = true :=
  rup_sound r251 [r247, r233, r217, r57, r250, r85, r8, r37, r75, r248, r1, r130, r99] (by rfl) a (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a (step250 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step248 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.2.2.2.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_nil a))))))))))))))

theorem step252 (a : Nat → Bool) (h : Inputs a) : r252.eval a = true :=
  rup_sound r252 [r233, r247, r251, r242, r8, r217, r12, r5, r17] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step247 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a (step217 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_nil a))))))))))

theorem step253 (a : Nat → Bool) (h : Inputs a) : r253.eval a = true :=
  rup_sound r253 [r217, r233, r247, r251, r242, r8, r252, r46, r167, r11, r17] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step233 a h) (holds_cons a (step247 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a (step252 a h) (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a h.2.2.2.2.1.1.2.2 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_nil a))))))))))))

theorem step254 (a : Nat → Bool) (h : Inputs a) : r254.eval a = true :=
  rup_sound r254 [r251, r242, r247, r233, r217, r8, r252, r46, r253, r41, r175, r4, r17] (by rfl) a (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a (step252 a h) (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a (step253 a h) (holds_cons a h.1.1.2.2.2.2.1 (holds_cons a h.2.2.2.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_nil a))))))))))))))

theorem step255 (a : Nat → Bool) (h : Inputs a) : r255.eval a = true :=
  rup_sound r255 [r251, r242, r247, r217, r4, r5, r46] (by rfl) a (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.1.1.2.1 (holds_nil a))))))))

theorem step256 (a : Nat → Bool) (h : Inputs a) : r256.eval a = true :=
  rup_sound r256 [r254, r251, r242, r247, r233, r217, r255, r27, r17, r239, r176, r46] (by rfl) a (holds_cons a (step254 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step255 a h) (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_cons a (step239 a h) (holds_cons a h.2.2.2.2.2.2.2.2 (holds_cons a h.1.2.1.1.1.2.1 (holds_nil a)))))))))))))

theorem step257 (a : Nat → Bool) (h : Inputs a) : r257.eval a = true :=
  rup_sound r257 [r22, r17, r11] (by rfl) a (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a))))

theorem step258 (a : Nat → Bool) (h : Inputs a) : r258.eval a = true :=
  rup_sound r258 [r256, r254, r251, r242, r247, r233, r217, r257, r5, r46, r60, r11] (by rfl) a (holds_cons a (step256 a h) (holds_cons a (step254 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step257 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a)))))))))))))

theorem step259 (a : Nat → Bool) (h : Inputs a) : r259.eval a = true :=
  rup_sound r259 [r254, r251, r242, r247, r217, r256, r258, r41, r27, r5] (by rfl) a (holds_cons a (step254 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step217 a h) (holds_cons a (step256 a h) (holds_cons a (step258 a h) (holds_cons a h.1.1.2.2.2.2.1 (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_nil a)))))))))))

theorem step260 (a : Nat → Bool) (h : Inputs a) : r260.eval a = true :=
  rup_sound r260 [r259, r254, r251, r242, r247, r233, r2, r5, r60] (by rfl) a (holds_cons a (step259 a h) (holds_cons a (step254 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.2.1.1 (holds_nil a))))))))))

theorem step261 (a : Nat → Bool) (h : Inputs a) : r261.eval a = true :=
  rup_sound r261 [r259, r254, r251, r242, r247, r233, r217, r260, r22, r27, r173, r11, r60] (by rfl) a (holds_cons a (step259 a h) (holds_cons a (step254 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step247 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step260 a h) (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.2.2.2.2.2.1.2.2 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.2.1.2.2.1.1 (holds_nil a))))))))))))))

theorem step262 (a : Nat → Bool) (h : Inputs a) : r262.eval a = true :=
  rup_sound r262 [r217, r233, r247, r251, r242, r254, r259, r261, r7, r27, r4, r2, r5, r65] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step233 a h) (holds_cons a (step247 a h) (holds_cons a (step251 a h) (holds_cons a (step242 a h) (holds_cons a (step254 a h) (holds_cons a (step259 a h) (holds_cons a (step261 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.2.2.2.2 (holds_nil a)))))))))))))))

theorem step263 (a : Nat → Bool) (h : Inputs a) : r263.eval a = true :=
  rup_sound r263 [r36, r74, r101, r2] (by rfl) a (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))

theorem step264 (a : Nat → Bool) (h : Inputs a) : r264.eval a = true :=
  rup_sound r264 [r262, r36, r102, r263, r5, r71, r98, r2] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a (step263 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))

theorem step265 (a : Nat → Bool) (h : Inputs a) : r265.eval a = true :=
  rup_sound r265 [r36, r71, r0, r93, r89, r2] (by rfl) a (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))

theorem step266 (a : Nat → Bool) (h : Inputs a) : r266.eval a = true :=
  rup_sound r266 [r262, r264, r265, r36, r5, r74, r0, r2, r92] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step264 a h) (holds_cons a (step265 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_nil a))))))))))

theorem step267 (a : Nat → Bool) (h : Inputs a) : r267.eval a = true :=
  rup_sound r267 [r264, r262, r36, r266, r75, r93, r0] (by rfl) a (holds_cons a (step264 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step266 a h) (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))

theorem step268 (a : Nat → Bool) (h : Inputs a) : r268.eval a = true :=
  rup_sound r268 [r80, r83, r5] (by rfl) a (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_nil a))))

theorem step269 (a : Nat → Bool) (h : Inputs a) : r269.eval a = true :=
  rup_sound r269 [r262, r36, r267, r84, r268, r2, r60, r59, r5] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step267 a h) (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a (step268 a h) (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.2.1.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_nil a))))))))))

theorem step270 (a : Nat → Bool) (h : Inputs a) : r270.eval a = true :=
  rup_sound r270 [r262, r36, r269, r55, r52, r5, r84, r56, r75, r102, r93, r124] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step269 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.2.2.1.2.2.1 (holds_nil a)))))))))))))

theorem step271 (a : Nat → Bool) (h : Inputs a) : r271.eval a = true :=
  rup_sound r271 [r270, r262, r36, r55, r52, r5, r84, r93, r3] (by rfl) a (holds_cons a (step270 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step272 (a : Nat → Bool) (h : Inputs a) : r272.eval a = true :=
  rup_sound r272 [r93, r84, r36, r74, r99, r0] (by rfl) a (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))

end W868.SixRUP

#print axioms W868.SixRUP.step272
