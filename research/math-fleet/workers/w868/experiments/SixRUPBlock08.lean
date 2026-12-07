module
prelude
public import W868Draft.SixRUPBlock07

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step369 (a : Nat → Bool) (h : Inputs a) : r369.eval a = true :=
  rup_sound r369 [r366, r341, r347, r1, r367, r368, r83, r81, r2] (by rfl) a (holds_cons a (step366 a h) (holds_cons a (step341 a h) (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a (step367 a h) (holds_cons a (step368 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))

theorem step370 (a : Nat → Bool) (h : Inputs a) : r370.eval a = true :=
  rup_sound r370 [r326, r71, r88, r89, r87, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))

theorem step371 (a : Nat → Bool) (h : Inputs a) : r371.eval a = true :=
  rup_sound r371 [r326, r341, r360, r366, r370, r369, r68, r1, r100, r99, r343] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step360 a h) (holds_cons a (step366 a h) (holds_cons a (step370 a h) (holds_cons a (step369 a h) (holds_cons a h.1.2.2.1.1.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a (step343 a h) (holds_nil a))))))))))))

theorem step372 (a : Nat → Bool) (h : Inputs a) : r372.eval a = true :=
  rup_sound r372 [r326, r371, r30, r341, r6, r25, r10, r140, r83] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.2.2.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_nil a))))))))))

theorem step373 (a : Nat → Bool) (h : Inputs a) : r373.eval a = true :=
  rup_sound r373 [r326, r371, r30, r341, r372, r39, r38, r11, r7, r25] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step372 a h) (holds_cons a h.1.1.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_nil a)))))))))))

theorem step374 (a : Nat → Bool) (h : Inputs a) : r374.eval a = true :=
  rup_sound r374 [r326, r373, r371, r30, r341, r25, r6, r38, r90, r138] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step373 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.2.1.1.1.1.2.1 (holds_cons a h.2.2.1.1.2.1.2.1 (holds_nil a)))))))))))

theorem step375 (a : Nat → Bool) (h : Inputs a) : r375.eval a = true :=
  rup_sound r375 [r326, r371, r30, r341, r374, r11, r38, r6, r10, r83] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step374 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_nil a)))))))))))

theorem step376 (a : Nat → Bool) (h : Inputs a) : r376.eval a = true :=
  rup_sound r376 [r326, r371, r30, r341, r373, r375, r39, r6, r25, r81, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step373 a h) (holds_cons a (step375 a h) (holds_cons a h.1.1.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))))))))

theorem step377 (a : Nat → Bool) (h : Inputs a) : r377.eval a = true :=
  rup_sound r377 [r326, r371, r30, r341, r63, r347, r6, r38, r75, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a (step347 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))

theorem step378 (a : Nat → Bool) (h : Inputs a) : r378.eval a = true :=
  rup_sound r378 [r326, r377, r376, r371, r30, r341, r6, r38, r37, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step377 a h) (holds_cons a (step376 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))

theorem step379 (a : Nat → Bool) (h : Inputs a) : r379.eval a = true :=
  rup_sound r379 [r326, r377, r376, r371, r30, r341, r378, r25, r82, r10, r38, r37, r139] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step377 a h) (holds_cons a (step376 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step378 a h) (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.2.2.1.1.2.1.2.2 (holds_nil a))))))))))))))

theorem step380 (a : Nat → Bool) (h : Inputs a) : r380.eval a = true :=
  rup_sound r380 [r326, r371, r30, r341, r377, r376, r379, r39, r6, r25, r82, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step377 a h) (holds_cons a (step376 a h) (holds_cons a (step379 a h) (holds_cons a h.1.1.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))))))))

theorem step381 (a : Nat → Bool) (h : Inputs a) : r381.eval a = true :=
  rup_sound r381 [r326, r380, r371, r30, r39, r33, r71, r88, r10] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a h.1.1.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))))))

theorem step382 (a : Nat → Bool) (h : Inputs a) : r382.eval a = true :=
  rup_sound r382 [r326, r381, r380, r371, r30, r341, r356, r10, r32, r31, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step381 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step356 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.1.1.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))))

theorem step383 (a : Nat → Bool) (h : Inputs a) : r383.eval a = true :=
  rup_sound r383 [r326, r380, r371, r30, r341, r25, r89, r87, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))

theorem step384 (a : Nat → Bool) (h : Inputs a) : r384.eval a = true :=
  rup_sound r384 [r326, r381, r380, r371, r30, r341, r63, r70, r69, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step381 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a)))))))))))

theorem step385 (a : Nat → Bool) (h : Inputs a) : r385.eval a = true :=
  rup_sound r385 [r326, r380, r371, r30, r341, r381, r383, r384, r382, r356, r38, r37, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step381 a h) (holds_cons a (step383 a h) (holds_cons a (step384 a h) (holds_cons a (step382 a h) (holds_cons a (step356 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))))))

theorem step386 (a : Nat → Bool) (h : Inputs a) : r386.eval a = true :=
  rup_sound r386 [r326, r383, r385, r380, r371, r30, r341, r11, r63, r69, r7] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step383 a h) (holds_cons a (step385 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))))))

theorem step387 (a : Nat → Bool) (h : Inputs a) : r387.eval a = true :=
  rup_sound r387 [r326, r385, r380, r371, r30, r341, r383, r386, r32, r38, r10, r63, r69, r149] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step385 a h) (holds_cons a (step380 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step341 a h) (holds_cons a (step383 a h) (holds_cons a (step386 a h) (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.2.2.1 (holds_cons a h.1.2.2.1.1.2.2.1 (holds_cons a h.2.2.1.2.2.1.2.1 (holds_nil a)))))))))))))))

theorem step388 (a : Nat → Bool) (h : Inputs a) : r388.eval a = true :=
  rup_sound r388 [r326, r341, r371, r30, r380, r385, r387, r39, r33, r71, r10, r25, r89, r87, r137] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step341 a h) (holds_cons a (step371 a h) (holds_cons a h.1.1.2.1.2.2.1 (holds_cons a (step380 a h) (holds_cons a (step385 a h) (holds_cons a (step387 a h) (holds_cons a h.1.1.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.1.1.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.2.2.2.2 (holds_cons a h.2.2.1.1.2.1.1 (holds_nil a))))))))))))))))

theorem step389 (a : Nat → Bool) (h : Inputs a) : r389.eval a = true :=
  rup_sound r389 [r326, r388, r71, r36, r52, r265, r86, r84, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.1.1.2.2.1 (holds_cons a (step265 a h) (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))

theorem step390 (a : Nat → Bool) (h : Inputs a) : r390.eval a = true :=
  rup_sound r390 [r326, r388, r86, r11, r93, r22, r2] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.1.2.2.2.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))

theorem step391 (a : Nat → Bool) (h : Inputs a) : r391.eval a = true :=
  rup_sound r391 [r326, r388, r89, r35, r0] (by rfl) a (holds_cons a (step326 a h) (holds_cons a (step388 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.2.2.1.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))

theorem step392 (a : Nat → Bool) (h : Inputs a) : r392.eval a = true :=
  rup_sound r392 [r388, r389, r390, r391, r11, r7, r93] (by rfl) a (holds_cons a (step388 a h) (holds_cons a (step389 a h) (holds_cons a (step390 a h) (holds_cons a (step391 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_nil a))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step392
