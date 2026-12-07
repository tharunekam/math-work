module
prelude
public import W868Draft.SixRUPBlock09

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step417 (a : Nat → Bool) (h : Inputs a) : r417.eval a = true :=
  rup_sound r417 [r326, r388, r416, r415, r414, r49, r407, r398, r11, r35, r4, r332, r228, r3] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step416 a h) (holds_cons a (step415 a h) (holds_cons a (step414 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step407 a h) (holds_cons a (step398 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a (step332 a h) (holds_cons a (step228 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))))))))

theorem step418 (a : Nat → Bool) (h : Inputs a) : r418.eval a = true :=
  rup_sound r418 [r326, r388, r398, r407, r414, r49, r415, r416, r417, r20, r4, r72, r75, r3] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step398 a h) (holds_cons a (step407 a h) (holds_cons a (step414 a h) (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a (step415 a h) (holds_cons a (step416 a h) (holds_cons a (step417 a h) (holds_cons a h.1.1.1.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))))))))

theorem step419 (a : Nat → Bool) (h : Inputs a) : r419.eval a = true :=
  rup_sound r419 [r418, r326, r30] (by rfl) a (holds_cons a (step418 a h) (holds_cons a (step326 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_nil a))))

theorem step420 (a : Nat → Bool) (h : Inputs a) : r420.eval a = true :=
  rup_sound r420 [r326, r419, r418, r68, r329, r4, r285] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step419 a h) (holds_cons a (step418 a h) (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a (step329 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a (step285 a h) (holds_nil a))))))))

theorem step421 (a : Nat → Bool) (h : Inputs a) : r421.eval a = true :=
  rup_sound r421 [r419, r388, r418, r326, r4, r96, r99, r102, r3] (by rfl) a (holds_cons a (step419 a h) (holds_cons a (step388 a h) (holds_cons a (step418 a h) (holds_cons a (step326 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step422 (a : Nat → Bool) (h : Inputs a) : r422.eval a = true :=
  rup_sound r422 [r419, r326, r388, r420, r421, r93, r95, r49, r2] (by rfl) a (holds_cons a (step419 a h) (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step420 a h) (holds_cons a (step421 a h) (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.1.2.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))

theorem step423 (a : Nat → Bool) (h : Inputs a) : r423.eval a = true :=
  rup_sound r423 [r419, r418, r326, r388, r422, r327, r97, r100, r103, r3, r93, r95, r68, r109] (by rfl) a (holds_cons a (step419 a h) (holds_cons a (step418 a h) (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a (step422 a h) (holds_cons a (step327 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a h.2.1.1.2.2.2.2.2 (holds_nil a)))))))))))))))

theorem step424 (a : Nat → Bool) (h : Inputs a) : r424.eval a = true :=
  rup_sound r424 [r326, r418, r388, r419, r423, r44, r63, r86, r85, r2, r96, r99, r93, r102, r121] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step418 a h) (holds_cons a (step388 a h) (holds_cons a (step419 a h) (holds_cons a (step423 a h) (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.2.2.1.1.1 (holds_nil a))))))))))))))))

theorem step425 (a : Nat → Bool) (h : Inputs a) : r425.eval a = true :=
  rup_sound r425 [r326, r418, r388, r424, r419, r44, r85, r413] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step418 a h) (holds_cons a (step388 a h) (holds_cons a (step424 a h) (holds_cons a (step419 a h) (holds_cons a h.1.2.1.1.1.1.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step413 a h) (holds_nil a)))))))))

theorem step426 (a : Nat → Bool) (h : Inputs a) : r426.eval a = true :=
  rup_sound r426 [r388, r425, r424, r419, r52, r330] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step425 a h) (holds_cons a (step424 a h) (holds_cons a (step419 a h) (holds_cons a h.1.2.1.1.2.2.1 (holds_cons a (step330 a h) (holds_nil a)))))))

theorem step427 (a : Nat → Bool) (h : Inputs a) : r427.eval a = true :=
  rup_sound r427 [r425, r326, r424, r418, r388, r426, r419, r342, r263, r3, r77, r104, r2] (by rfl) a (holds_cons a (step425 a h) (holds_cons a (step326 a h) (holds_cons a (step424 a h) (holds_cons a (step418 a h) (holds_cons a (step388 a h) (holds_cons a (step426 a h) (holds_cons a (step419 a h) (holds_cons a (step342 a h) (holds_cons a (step263 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.2.1.1.2.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))))))

theorem step428 (a : Nat → Bool) (h : Inputs a) : r428.eval a = true :=
  rup_sound r428 [r424, r426, r418, r388, r425, r419, r342, r427, r272, r102, r3] (by rfl) a (holds_cons a (step424 a h) (holds_cons a (step426 a h) (holds_cons a (step418 a h) (holds_cons a (step388 a h) (holds_cons a (step425 a h) (holds_cons a (step419 a h) (holds_cons a (step342 a h) (holds_cons a (step427 a h) (holds_cons a (step272 a h) (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))))

theorem step429 (a : Nat → Bool) (h : Inputs a) : r429.eval a = true :=
  rup_sound r429 [r388, r326, r418, r426, r419, r428, r93, r95, r68, r2] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step326 a h) (holds_cons a (step418 a h) (holds_cons a (step426 a h) (holds_cons a (step419 a h) (holds_cons a (step428 a h) (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step430 (a : Nat → Bool) (h : Inputs a) : r430.eval a = true :=
  rup_sound r430 [r429, r418, r97] (by rfl) a (holds_cons a (step429 a h) (holds_cons a (step418 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_nil a))))

theorem step431 (a : Nat → Bool) (h : Inputs a) : r431.eval a = true :=
  rup_sound r431 [r429, r418, r326, r100] (by rfl) a (holds_cons a (step429 a h) (holds_cons a (step418 a h) (holds_cons a (step326 a h) (holds_cons a h.2.1.1.2.1.1.2 (holds_nil a)))))

theorem step432 (a : Nat → Bool) (h : Inputs a) : r432.eval a = true :=
  rup_sound r432 [r429, r418, r388, r103] (by rfl) a (holds_cons a (step429 a h) (holds_cons a (step418 a h) (holds_cons a (step388 a h) (holds_cons a h.2.1.1.2.1.2.2.2 (holds_nil a)))))

theorem step433 (a : Nat → Bool) (h : Inputs a) : r433.eval a = true :=
  rup_sound r433 [r429, r388, r424, r94] (by rfl) a (holds_cons a (step429 a h) (holds_cons a (step388 a h) (holds_cons a (step424 a h) (holds_cons a h.2.1.1.1.2.1.2.1 (holds_nil a)))))

theorem step434 (a : Nat → Bool) (h : Inputs a) : r434.eval a = true :=
  rup_sound r434 [r432, r431, r419, r425, r430, r433, r3] (by rfl) a (holds_cons a (step432 a h) (holds_cons a (step431 a h) (holds_cons a (step419 a h) (holds_cons a (step425 a h) (holds_cons a (step430 a h) (holds_cons a (step433 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step434
