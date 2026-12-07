module
prelude
public import W868Draft.SixRUPBlock06

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step345 (a : Nat → Bool) (h : Inputs a) : r345.eval a = true :=
  rup_sound r345 [r341, r342, r344, r309, r99, r1] (by rfl) a (holds_cons a (step341 a h) (holds_cons a (step342 a h) (holds_cons a (step344 a h) (holds_cons a (step309 a h) (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))))

theorem step346 (a : Nat → Bool) (h : Inputs a) : r346.eval a = true :=
  rup_sound r346 [r326, r341, r345, r97, r100, r1, r63, r77, r3] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step345 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step347 (a : Nat → Bool) (h : Inputs a) : r347.eval a = true :=
  rup_sound r347 [r326, r341, r63, r77, r6] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.2.1.1.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_nil a))))))

theorem step348 (a : Nat → Bool) (h : Inputs a) : r348.eval a = true :=
  rup_sound r348 [r326, r346, r341, r347, r0, r1, r82] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step346 a h) (holds_cons a (step341 a h) (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.1.1 (holds_nil a))))))))

theorem step349 (a : Nat → Bool) (h : Inputs a) : r349.eval a = true :=
  rup_sound r349 [r326, r346, r341, r348, r71, r0, r82, r79, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step346 a h) (holds_cons a (step341 a h) (holds_cons a (step348 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))))))

theorem step350 (a : Nat → Bool) (h : Inputs a) : r350.eval a = true :=
  rup_sound r350 [r326, r71, r80, r78, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))

theorem step351 (a : Nat → Bool) (h : Inputs a) : r351.eval a = true :=
  rup_sound r351 [r349, r346, r341, r71, r0, r350, r10, r83, r81, r2] (by rfl) a (holds_cons a (step349 a h) (holds_cons a (step346 a h) (holds_cons a (step341 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a (step350 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step352 (a : Nat → Bool) (h : Inputs a) : r352.eval a = true :=
  rup_sound r352 [r341, r346, r349, r351, r347, r0, r1, r83, r81, r2] (by rfl) a (holds_cons a (step341 a h) (holds_cons a (step346 a h) (holds_cons a (step349 a h) (holds_cons a (step351 a h) (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step353 (a : Nat → Bool) (h : Inputs a) : r353.eval a = true :=
  rup_sound r353 [r326, r352, r341, r0, r1, r82, r83, r11] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step352 a h) (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a)))))))))

theorem step354 (a : Nat → Bool) (h : Inputs a) : r354.eval a = true :=
  rup_sound r354 [r326, r352, r341, r353, r63, r6, r286, r4, r7, r76] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step352 a h) (holds_cons a (step341 a h) (holds_cons a (step353 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step286 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_nil a)))))))))))

theorem step355 (a : Nat → Bool) (h : Inputs a) : r355.eval a = true :=
  rup_sound r355 [r326, r63, r329, r70, r69, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a (step329 a h) (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))

theorem step356 (a : Nat → Bool) (h : Inputs a) : r356.eval a = true :=
  rup_sound r356 [r326, r82, r79, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))

theorem step357 (a : Nat → Bool) (h : Inputs a) : r357.eval a = true :=
  rup_sound r357 [r352, r341, r354, r355, r0, r356, r11, r80, r83, r10] (by rfl) a (holds_cons a (step352 a h) (holds_cons a (step341 a h) (holds_cons a (step354 a h) (holds_cons a (step355 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a (step356 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))))))

theorem step358 (a : Nat → Bool) (h : Inputs a) : r358.eval a = true :=
  rup_sound r358 [r326, r357, r352, r341, r97, r96, r329, r4, r2, r80, r83, r119] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step357 a h) (holds_cons a (step352 a h) (holds_cons a (step341 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a (step329 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.2.1.2.1.2.2.2.1 (holds_nil a)))))))))))))

theorem step359 (a : Nat → Bool) (h : Inputs a) : r359.eval a = true :=
  rup_sound r359 [r326, r358, r357, r352, r341, r1, r100, r99, r4, r2, r83] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step358 a h) (holds_cons a (step357 a h) (holds_cons a (step352 a h) (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_nil a))))))))))))

theorem step360 (a : Nat → Bool) (h : Inputs a) : r360.eval a = true :=
  rup_sound r360 [r326, r341, r352, r357, r358, r359, r63, r286, r4, r100, r3, r114, r76] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step352 a h) (holds_cons a (step357 a h) (holds_cons a (step358 a h) (holds_cons a (step359 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a (step286 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.1.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_nil a))))))))))))))

theorem step361 (a : Nat → Bool) (h : Inputs a) : r361.eval a = true :=
  rup_sound r361 [r326, r360, r68, r341, r1, r100, r99, r2, r92, r83, r107] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step360 a h) (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.2.1.1.2.2.2.1 (holds_nil a))))))))))))

theorem step362 (a : Nat → Bool) (h : Inputs a) : r362.eval a = true :=
  rup_sound r362 [r326, r360, r341, r68, r361, r97, r89, r96, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step360 a h) (holds_cons a (step341 a h) (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a (step361 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))

theorem step363 (a : Nat → Bool) (h : Inputs a) : r363.eval a = true :=
  rup_sound r363 [r326, r362, r360, r341, r89, r87, r7, r63, r2, r82, r79, r131] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step362 a h) (holds_cons a (step360 a h) (holds_cons a (step341 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.2.1.2.2.2.2.2.2 (holds_nil a)))))))))))))

theorem step364 (a : Nat → Bool) (h : Inputs a) : r364.eval a = true :=
  rup_sound r364 [r363, r362, r360, r341, r6, r286, r92, r7] (by rfl) a (holds_cons a (step363 a h) (holds_cons a (step362 a h) (holds_cons a (step360 a h) (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step286 a h) (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))

theorem step365 (a : Nat → Bool) (h : Inputs a) : r365.eval a = true :=
  rup_sound r365 [r326, r363, r362, r360, r341, r1, r364, r83, r82, r133, r2, r248] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step363 a h) (holds_cons a (step362 a h) (holds_cons a (step360 a h) (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a (step364 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.2.2.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a (step248 a h) (holds_nil a)))))))))))))

theorem step366 (a : Nat → Bool) (h : Inputs a) : r366.eval a = true :=
  rup_sound r366 [r326, r341, r362, r363, r365, r63, r6, r286, r364, r7, r115, r76] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step362 a h) (holds_cons a (step363 a h) (holds_cons a (step365 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step286 a h) (holds_cons a (step364 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.2.1.2.1.2.1.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_nil a)))))))))))))

theorem step367 (a : Nat → Bool) (h : Inputs a) : r367.eval a = true :=
  rup_sound r367 [r326, r341, r366, r347, r1, r360, r82, r91, r6] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step366 a h) (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a (step360 a h) (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.2.1.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_nil a))))))))))

theorem step368 (a : Nat → Bool) (h : Inputs a) : r368.eval a = true :=
  rup_sound r368 [r367, r341, r366, r347, r1, r360, r6, r286, r92, r2] (by rfl) a (holds_cons a (step367 a h) (holds_cons a (step341 a h) (holds_cons a (step366 a h) (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a (step360 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step286 a h) (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step368
