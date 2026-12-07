module
prelude
public import W868Draft.SixRUPBlock05

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step321 (a : Nat → Bool) (h : Inputs a) : r321.eval a = true :=
  rup_sound r321 [r262, r319, r36, r301, r6, r249, r38, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step249 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a)))))))))

theorem step322 (a : Nat → Bool) (h : Inputs a) : r322.eval a = true :=
  rup_sound r322 [r262, r319, r36, r301, r320, r321, r291, r10, r38, r37, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a (step320 a h) (holds_cons a (step321 a h) (holds_cons a (step291 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a))))))))))))

theorem step323 (a : Nat → Bool) (h : Inputs a) : r323.eval a = true :=
  rup_sound r323 [r262, r319, r36, r301, r322, r88, r321, r23, r24, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a (step322 a h) (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a (step321 a h) (holds_cons a h.1.1.2.1.1.1.2 (holds_cons a h.1.1.2.1.1.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a)))))))))))

theorem step324 (a : Nat → Bool) (h : Inputs a) : r324.eval a = true :=
  rup_sound r324 [r262, r319, r36, r301, r97, r28, r29, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a)))))))))

theorem step325 (a : Nat → Bool) (h : Inputs a) : r325.eval a = true :=
  rup_sound r325 [r262, r319, r36, r301, r324, r323, r71, r321, r61, r62, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a (step324 a h) (holds_cons a (step323 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step321 a h) (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a))))))))))))

theorem step326 (a : Nat → Bool) (h : Inputs a) : r326.eval a = true :=
  rup_sound r326 [r262, r301, r319, r36, r325, r55, r57, r48, r19, r10, r97, r28, r29, r43, r163] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step301 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step325 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.2 (holds_cons a h.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_cons a h.2.2.2.1.2.2.2.1 (holds_nil a))))))))))))))))

theorem step327 (a : Nat → Bool) (h : Inputs a) : r327.eval a = true :=
  rup_sound r327 [r326, r57, r54, r49, r30, r44, r97, r3] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.1.1.2.2.2.2 (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))

theorem step328 (a : Nat → Bool) (h : Inputs a) : r328.eval a = true :=
  rup_sound r328 [r326, r49, r54, r57, r327, r10, r63, r20, r3, r71, r70, r69, r143] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.2.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a (step327 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.2.2.1.2.1.1.1 (holds_nil a))))))))))))))

theorem step329 (a : Nat → Bool) (h : Inputs a) : r329.eval a = true :=
  rup_sound r329 [r326, r63, r71, r69, r4] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_nil a))))))

theorem step330 (a : Nat → Bool) (h : Inputs a) : r330.eval a = true :=
  rup_sound r330 [r326, r49, r55, r58, r3] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))

theorem step331 (a : Nat → Bool) (h : Inputs a) : r331.eval a = true :=
  rup_sound r331 [r326, r328, r49, r63, r20, r329, r330, r4, r75, r3, r208, r285, r145] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.2.2.2.2.1 (holds_cons a (step329 a h) (holds_cons a (step330 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a (step208 a h) (holds_cons a (step285 a h) (holds_cons a h.2.2.1.2.1.2.1 (holds_nil a))))))))))))))

theorem step332 (a : Nat → Bool) (h : Inputs a) : r332.eval a = true :=
  rup_sound r332 [r326, r49, r99, r53, r11] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a))))))

theorem step333 (a : Nat → Bool) (h : Inputs a) : r333.eval a = true :=
  rup_sound r333 [r326, r331, r328, r49, r330, r4, r332, r3, r126, r56] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step330 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a (step332 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_nil a)))))))))))

theorem step334 (a : Nat → Bool) (h : Inputs a) : r334.eval a = true :=
  rup_sound r334 [r326, r331, r328, r49, r11, r332, r297] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a (step332 a h) (holds_cons a (step297 a h) (holds_nil a))))))))

theorem step335 (a : Nat → Bool) (h : Inputs a) : r335.eval a = true :=
  rup_sound r335 [r326, r331, r49, r55, r58, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step331 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))

theorem step336 (a : Nat → Bool) (h : Inputs a) : r336.eval a = true :=
  rup_sound r336 [r326, r331, r328, r49, r333, r30, r335, r11, r334, r38, r152] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step333 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step335 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a (step334 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.2.2.1.2.2.2.2.1 (holds_nil a))))))))))))

theorem step337 (a : Nat → Bool) (h : Inputs a) : r337.eval a = true :=
  rup_sound r337 [r326, r331, r328, r49, r336, r44, r335, r11, r334, r83, r10, r127, r38] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step336 a h) (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a (step335 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a (step334 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.2.1.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_nil a))))))))))))))

theorem step338 (a : Nat → Bool) (h : Inputs a) : r338.eval a = true :=
  rup_sound r338 [r326, r337, r331, r328, r49, r30, r335, r11, r32, r38, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step337 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step335 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))))))))

theorem step339 (a : Nat → Bool) (h : Inputs a) : r339.eval a = true :=
  rup_sound r339 [r326, r338, r337, r331, r328, r49, r11, r334, r4, r83, r80, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step338 a h) (holds_cons a (step337 a h) (holds_cons a (step331 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a (step334 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))))))))

theorem step340 (a : Nat → Bool) (h : Inputs a) : r340.eval a = true :=
  rup_sound r340 [r326, r338, r337, r328, r49, r339, r44, r96, r4] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step338 a h) (holds_cons a (step337 a h) (holds_cons a (step328 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step339 a h) (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_nil a))))))))))

theorem step341 (a : Nat → Bool) (h : Inputs a) : r341.eval a = true :=
  rup_sound r341 [r326, r49, r328, r331, r337, r338, r340, r55, r58, r335, r44, r98, r96, r125] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step328 a h) (holds_cons a (step331 a h) (holds_cons a (step337 a h) (holds_cons a (step338 a h) (holds_cons a (step340 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.2.1 (holds_cons a (step335 a h) (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.2.1.2.2.1.2.2.2 (holds_nil a)))))))))))))))

theorem step342 (a : Nat → Bool) (h : Inputs a) : r342.eval a = true :=
  rup_sound r342 [r326, r71, r98, r96, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))

theorem step343 (a : Nat → Bool) (h : Inputs a) : r343.eval a = true :=
  rup_sound r343 [r341, r342, r1, r2, r101] (by rfl) a (holds_cons a (step341 a h) (holds_cons a (step342 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_nil a))))))

theorem step344 (a : Nat → Bool) (h : Inputs a) : r344.eval a = true :=
  rup_sound r344 [r326, r341, r342, r343, r63, r77, r113, r3, r101] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step342 a h) (holds_cons a (step343 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.2.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_nil a))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step344
