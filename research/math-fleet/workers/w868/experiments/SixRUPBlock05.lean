module
prelude
public import W868Draft.SixRUPBlock04

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step297 (a : Nat → Bool) (h : Inputs a) : r297.eval a = true :=
  rup_sound r297 [r56, r47, r10] (by rfl) a (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))

theorem step298 (a : Nat → Bool) (h : Inputs a) : r298.eval a = true :=
  rup_sound r298 [r296, r262, r295, r55, r277, r12, r297, r5, r89, r123, r10, r80] (by rfl) a (holds_cons a (step296 a h) (holds_cons a (step262 a h) (holds_cons a (step295 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a (step277 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a (step297 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.2.1.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_nil a)))))))))))))

theorem step299 (a : Nat → Bool) (h : Inputs a) : r299.eval a = true :=
  rup_sound r299 [r296, r262, r295, r55, r277, r298, r71, r5, r61, r75, r157, r3, r47] (by rfl) a (holds_cons a (step296 a h) (holds_cons a (step262 a h) (holds_cons a (step295 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a (step277 a h) (holds_cons a (step298 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.2.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_nil a))))))))))))))

theorem step300 (a : Nat → Bool) (h : Inputs a) : r300.eval a = true :=
  rup_sound r300 [r299, r296, r262, r295, r55, r71, r5, r61, r285] (by rfl) a (holds_cons a (step299 a h) (holds_cons a (step296 a h) (holds_cons a (step262 a h) (holds_cons a (step295 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a (step285 a h) (holds_nil a))))))))))

theorem step301 (a : Nat → Bool) (h : Inputs a) : r301.eval a = true :=
  rup_sound r301 [r262, r277, r295, r55, r296, r299, r300, r12, r98, r5, r42, r56, r47, r3] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step277 a h) (holds_cons a (step295 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a (step296 a h) (holds_cons a (step299 a h) (holds_cons a (step300 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.2.2.2.2.2.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))))))))))))

theorem step302 (a : Nat → Bool) (h : Inputs a) : r302.eval a = true :=
  rup_sound r302 [r249, r3] (by rfl) a (holds_cons a (step249 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))

theorem step303 (a : Nat → Bool) (h : Inputs a) : r303.eval a = true :=
  rup_sound r303 [r97, r85, r43, r1] (by rfl) a (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))

theorem step304 (a : Nat → Bool) (h : Inputs a) : r304.eval a = true :=
  rup_sound r304 [r301, r262, r57, r48, r3] (by rfl) a (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))

theorem step305 (a : Nat → Bool) (h : Inputs a) : r305.eval a = true :=
  rup_sound r305 [r301, r97, r262, r303, r304, r1, r103, r94, r3] (by rfl) a (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step262 a h) (holds_cons a (step303 a h) (holds_cons a (step304 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step306 (a : Nat → Bool) (h : Inputs a) : r306.eval a = true :=
  rup_sound r306 [r301, r97, r262, r305, r55, r99, r101, r8, r85, r103, r94, r110] (by rfl) a (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step262 a h) (holds_cons a (step305 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.2.1.2.1.1.1.1 (holds_nil a)))))))))))))

theorem step307 (a : Nat → Bool) (h : Inputs a) : r307.eval a = true :=
  rup_sound r307 [r301, r97, r262, r55, r74, r99, r101, r8] (by rfl) a (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step262 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a)))))))))

theorem step308 (a : Nat → Bool) (h : Inputs a) : r308.eval a = true :=
  rup_sound r308 [r306, r307, r301, r97, r262, r62, r76, r67, r3] (by rfl) a (holds_cons a (step306 a h) (holds_cons a (step307 a h) (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step262 a h) (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a h.1.2.2.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step309 (a : Nat → Bool) (h : Inputs a) : r309.eval a = true :=
  rup_sound r309 [r61, r285] (by rfl) a (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a (step285 a h) (holds_nil a)))

theorem step310 (a : Nat → Bool) (h : Inputs a) : r310.eval a = true :=
  rup_sound r310 [r306, r307, r301, r97, r43, r304] (by rfl) a (holds_cons a (step306 a h) (holds_cons a (step307 a h) (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_cons a (step304 a h) (holds_nil a)))))))

theorem step311 (a : Nat → Bool) (h : Inputs a) : r311.eval a = true :=
  rup_sound r311 [r301, r262, r97, r306, r307, r308, r309, r310, r8, r85, r103, r94, r3] (by rfl) a (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step306 a h) (holds_cons a (step307 a h) (holds_cons a (step308 a h) (holds_cons a (step309 a h) (holds_cons a (step310 a h) (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))))))))

theorem step312 (a : Nat → Bool) (h : Inputs a) : r312.eval a = true :=
  rup_sound r312 [r262, r301, r94, r85, r311, r0, r74, r302, r3, r112, r76] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step301 a h) (holds_cons a h.2.1.1.1.2.1.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step311 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a (step302 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.1.2.1.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_nil a))))))))))))

theorem step313 (a : Nat → Bool) (h : Inputs a) : r313.eval a = true :=
  rup_sound r313 [r301, r262, r85, r312, r55, r304] (by rfl) a (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step312 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a (step304 a h) (holds_nil a)))))))

theorem step314 (a : Nat → Bool) (h : Inputs a) : r314.eval a = true :=
  rup_sound r314 [r313, r311, r301, r262, r55, r57, r48, r304, r10, r61, r62, r155] (by rfl) a (holds_cons a (step313 a h) (holds_cons a (step311 a h) (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.2 (holds_cons a (step304 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.2.2.2.1.1.1.2 (holds_nil a)))))))))))))

theorem step315 (a : Nat → Bool) (h : Inputs a) : r315.eval a = true :=
  rup_sound r315 [r314, r313, r301, r262, r291, r1, r61, r62, r8] (by rfl) a (holds_cons a (step314 a h) (holds_cons a (step313 a h) (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a (step291 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a))))))))))

theorem step316 (a : Nat → Bool) (h : Inputs a) : r316.eval a = true :=
  rup_sound r316 [r311, r301, r313, r314, r315, r6, r286, r8, r76, r225, r92, r0] (by rfl) a (holds_cons a (step311 a h) (holds_cons a (step301 a h) (holds_cons a (step313 a h) (holds_cons a (step314 a h) (holds_cons a (step315 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a (step286 a h) (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a (step225 a h) (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))))))))

theorem step317 (a : Nat → Bool) (h : Inputs a) : r317.eval a = true :=
  rup_sound r317 [r262, r301, r316, r88, r71, r311, r0, r79, r10, r83, r81, r129] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step301 a h) (holds_cons a (step316 a h) (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step311 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.2.1.2.2.2.2.1 (holds_nil a)))))))))))))

theorem step318 (a : Nat → Bool) (h : Inputs a) : r318.eval a = true :=
  rup_sound r318 [r262, r301, r316, r88, r71, r311, r317, r55, r57, r10] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step301 a h) (holds_cons a (step316 a h) (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step311 a h) (holds_cons a (step317 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))))))

theorem step319 (a : Nat → Bool) (h : Inputs a) : r319.eval a = true :=
  rup_sound r319 [r301, r262, r311, r316, r71, r88, r318, r85, r52, r0] (by rfl) a (holds_cons a (step301 a h) (holds_cons a (step262 a h) (holds_cons a (step311 a h) (holds_cons a (step316 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.1.1.1 (holds_cons a (step318 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.2.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))))))

theorem step320 (a : Nat → Bool) (h : Inputs a) : r320.eval a = true :=
  rup_sound r320 [r262, r319, r36, r301, r33, r10, r38, r79, r37, r135] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step319 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step301 a h) (holds_cons a h.1.1.2.2.1.1.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.2.2.1.1.1.2.2.1 (holds_nil a)))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step320
