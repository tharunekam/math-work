module
prelude
public import W868Draft.SixRUPBlock08

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step393 (a : Nat → Bool) (h : Inputs a) : r393.eval a = true :=
  rup_sound r393 [r326, r388, r389, r392, r49, r11, r35, r86, r50, r4] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step389 a h) (holds_cons a (step392 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.2.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_nil a)))))))))))

theorem step394 (a : Nat → Bool) (h : Inputs a) : r394.eval a = true :=
  rup_sound r394 [r326, r49, r20, r329] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.2.2.2.2.1 (holds_cons a (step329 a h) (holds_nil a)))))

theorem step395 (a : Nat → Bool) (h : Inputs a) : r395.eval a = true :=
  rup_sound r395 [r388, r326, r389, r393, r63, r69, r394, r7, r89, r35, r355] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a (step389 a h) (holds_cons a (step393 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a (step394 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a (step355 a h) (holds_nil a))))))))))))

theorem step396 (a : Nat → Bool) (h : Inputs a) : r396.eval a = true :=
  rup_sound r396 [r388, r326, r395, r51, r85, r71, r70, r69, r7] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a (step395 a h) (holds_cons a h.1.2.1.1.2.1.2.2 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))

theorem step397 (a : Nat → Bool) (h : Inputs a) : r397.eval a = true :=
  rup_sound r397 [r326, r388, r396, r395, r51, r85, r87, r34, r0] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step396 a h) (holds_cons a (step395 a h) (holds_cons a h.1.2.1.1.2.1.2.2 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.2.2 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))))

theorem step398 (a : Nat → Bool) (h : Inputs a) : r398.eval a = true :=
  rup_sound r398 [r388, r395, r85, r51, r396, r391, r397, r7, r88, r36, r0] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step395 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.1.1.2.1.2.2 (holds_cons a (step396 a h) (holds_cons a (step391 a h) (holds_cons a (step397 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))))))

theorem step399 (a : Nat → Bool) (h : Inputs a) : r399.eval a = true :=
  rup_sound r399 [r388, r85, r36, r94, r0] (by rfl) a (holds_cons a (step388 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))

theorem step400 (a : Nat → Bool) (h : Inputs a) : r400.eval a = true :=
  rup_sound r400 [r326, r388, r85, r35, r34, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))

theorem step401 (a : Nat → Bool) (h : Inputs a) : r401.eval a = true :=
  rup_sound r401 [r326, r388, r85, r399, r400, r0, r93, r95, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step399 a h) (holds_cons a (step400 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))

theorem step402 (a : Nat → Bool) (h : Inputs a) : r402.eval a = true :=
  rup_sound r402 [r326, r388, r85, r398, r401, r49, r54, r57, r3, r35, r36, r34, r151] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step398 a h) (holds_cons a (step401 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.2.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.2.2.1.2.2.2.1 (holds_nil a))))))))))))))

theorem step403 (a : Nat → Bool) (h : Inputs a) : r403.eval a = true :=
  rup_sound r403 [r388, r326, r85, r49, r20, r54, r57, r3] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.2.2.2.2.1 (holds_cons a h.1.2.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))

theorem step404 (a : Nat → Bool) (h : Inputs a) : r404.eval a = true :=
  rup_sound r404 [r326, r388, r398, r402, r403, r85, r73, r74, r72, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step398 a h) (holds_cons a (step402 a h) (holds_cons a (step403 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.2.2 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))

theorem step405 (a : Nat → Bool) (h : Inputs a) : r405.eval a = true :=
  rup_sound r405 [r388, r326, r404, r398, r402, r403, r85, r3, r302, r77, r76, r7] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a (step404 a h) (holds_cons a (step398 a h) (holds_cons a (step402 a h) (holds_cons a (step403 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a (step302 a h) (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))))

theorem step406 (a : Nat → Bool) (h : Inputs a) : r406.eval a = true :=
  rup_sound r406 [r388, r398, r402, r403, r36, r400] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step398 a h) (holds_cons a (step402 a h) (holds_cons a (step403 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step400 a h) (holds_nil a)))))))

theorem step407 (a : Nat → Bool) (h : Inputs a) : r407.eval a = true :=
  rup_sound r407 [r326, r388, r398, r85, r402, r403, r406, r405, r93, r94, r95, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step398 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step402 a h) (holds_cons a (step403 a h) (holds_cons a (step406 a h) (holds_cons a (step405 a h) (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))))

theorem step408 (a : Nat → Bool) (h : Inputs a) : r408.eval a = true :=
  rup_sound r408 [r388, r326, r95, r93, r407, r398, r2, r63, r7, r74, r77, r116] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.2.1.2.1.2.1.2.1 (holds_nil a)))))))))))))

theorem step409 (a : Nat → Bool) (h : Inputs a) : r409.eval a = true :=
  rup_sound r409 [r388, r326, r93, r95, r408, r36, r25, r7] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a (step408 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))

theorem step410 (a : Nat → Bool) (h : Inputs a) : r410.eval a = true :=
  rup_sound r410 [r326, r388, r409, r407, r398, r35, r36, r11, r63, r7, r72, r75, r150] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step409 a h) (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.2.1.2.2.1.2.2 (holds_nil a))))))))))))))

theorem step411 (a : Nat → Bool) (h : Inputs a) : r411.eval a = true :=
  rup_sound r411 [r388, r410, r409, r407, r398, r0, r4, r72, r75, r3] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step410 a h) (holds_cons a (step409 a h) (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))))

theorem step412 (a : Nat → Bool) (h : Inputs a) : r412.eval a = true :=
  rup_sound r412 [r326, r407, r411, r63, r390] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step407 a h) (holds_cons a (step411 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a (step390 a h) (holds_nil a))))))

theorem step413 (a : Nat → Bool) (h : Inputs a) : r413.eval a = true :=
  rup_sound r413 [r326, r388, r63, r86, r84, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))

theorem step414 (a : Nat → Bool) (h : Inputs a) : r414.eval a = true :=
  rup_sound r414 [r388, r326, r407, r398, r409, r410, r412, r413, r0, r74, r77, r3] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a (step409 a h) (holds_cons a (step410 a h) (holds_cons a (step412 a h) (holds_cons a (step413 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))))))

theorem step415 (a : Nat → Bool) (h : Inputs a) : r415.eval a = true :=
  rup_sound r415 [r326, r388, r414, r49, r407, r398, r36, r55, r58, r330, r63, r86, r84, r128] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step414 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.2.1 (holds_cons a (step330 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.2.1.2.2.2.1.2.2 (holds_nil a)))))))))))))))

theorem step416 (a : Nat → Bool) (h : Inputs a) : r416.eval a = true :=
  rup_sound r416 [r326, r388, r415, r414, r49, r407, r63, r86, r11] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step415 a h) (holds_cons a (step414 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step407 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step416
