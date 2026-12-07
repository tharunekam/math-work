module
prelude
public import W868Draft.SixRUPBlock03

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step273 (a : Nat → Bool) (h : Inputs a) : r273.eval a = true :=
  rup_sound r273 [r271, r270, r262, r36, r84, r93, r272, r3, r71, r265, r122, r98] (by rfl) a (holds_cons a (step271 a h) (holds_cons a (step270 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a (step272 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step265 a h) (holds_cons a h.2.1.2.2.1.1.2 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_nil a)))))))))))))

theorem step274 (a : Nat → Bool) (h : Inputs a) : r274.eval a = true :=
  rup_sound r274 [r36, r71, r265, r2, r98] (by rfl) a (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step265 a h) (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_nil a))))))

theorem step275 (a : Nat → Bool) (h : Inputs a) : r275.eval a = true :=
  rup_sound r275 [r273, r271, r270, r262, r36, r274, r5, r74, r263, r105] (by rfl) a (holds_cons a (step273 a h) (holds_cons a (step271 a h) (holds_cons a (step270 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step274 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a (step263 a h) (holds_cons a h.2.1.1.2.2.1.2.1 (holds_nil a)))))))))))

theorem step276 (a : Nat → Bool) (h : Inputs a) : r276.eval a = true :=
  rup_sound r276 [r36, r74, r83, r2] (by rfl) a (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))

theorem step277 (a : Nat → Bool) (h : Inputs a) : r277.eval a = true :=
  rup_sound r277 [r262, r36, r270, r271, r273, r275, r276, r5, r71, r2, r98, r89, r117] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.2.2.1 (holds_cons a (step270 a h) (holds_cons a (step271 a h) (holds_cons a (step273 a h) (holds_cons a (step275 a h) (holds_cons a (step276 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.2.1.2.1.2.1.2.2 (holds_nil a))))))))))))))

theorem step278 (a : Nat → Bool) (h : Inputs a) : r278.eval a = true :=
  rup_sound r278 [r262, r71, r2, r98, r80, r83, r89, r117] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.2.1.2.1.2.1.2.2 (holds_nil a)))))))))

theorem step279 (a : Nat → Bool) (h : Inputs a) : r279.eval a = true :=
  rup_sound r279 [r277, r278, r5, r8, r83] (by rfl) a (holds_cons a (step277 a h) (holds_cons a (step278 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_nil a))))))

theorem step280 (a : Nat → Bool) (h : Inputs a) : r280.eval a = true :=
  rup_sound r280 [r279, r277, r262, r5, r8, r101, r6, r111, r92] (by rfl) a (holds_cons a (step279 a h) (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.2.1.2.1.1.1.2 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_nil a))))))))))

theorem step281 (a : Nat → Bool) (h : Inputs a) : r281.eval a = true :=
  rup_sound r281 [r262, r279, r280, r71, r2, r98, r89, r0] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step279 a h) (holds_cons a (step280 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))))

theorem step282 (a : Nat → Bool) (h : Inputs a) : r282.eval a = true :=
  rup_sound r282 [r71, r98, r89, r0] (by rfl) a (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))

theorem step283 (a : Nat → Bool) (h : Inputs a) : r283.eval a = true :=
  rup_sound r283 [r281, r277, r262, r71, r282, r12, r99, r134, r0, r90] (by rfl) a (holds_cons a (step281 a h) (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a (step282 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.2.1.1.1.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.2.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step284 (a : Nat → Bool) (h : Inputs a) : r284.eval a = true :=
  rup_sound r284 [r6, r75, r248, r0] (by rfl) a (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step248 a h) (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))

theorem step285 (a : Nat → Bool) (h : Inputs a) : r285.eval a = true :=
  rup_sound r285 [r99, r66, r75, r3] (by rfl) a (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.2.2.1.1.1.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a)))))

theorem step286 (a : Nat → Bool) (h : Inputs a) : r286.eval a = true :=
  rup_sound r286 [r284, r99, r285, r1] (by rfl) a (holds_cons a (step284 a h) (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a (step285 a h) (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))

theorem step287 (a : Nat → Bool) (h : Inputs a) : r287.eval a = true :=
  rup_sound r287 [r281, r277, r283, r286] (by rfl) a (holds_cons a (step281 a h) (holds_cons a (step277 a h) (holds_cons a (step283 a h) (holds_cons a (step286 a h) (holds_nil a)))))

theorem step288 (a : Nat → Bool) (h : Inputs a) : r288.eval a = true :=
  rup_sound r288 [r277, r262, r281, r287, r61, r81, r12, r1, r98, r80, r89, r10] (by rfl) a (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a (step281 a h) (holds_cons a (step287 a h) (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a)))))))))))))

theorem step289 (a : Nat → Bool) (h : Inputs a) : r289.eval a = true :=
  rup_sound r289 [r277, r262, r33, r71, r12, r38, r29, r89, r10] (by rfl) a (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.2.1.1.1 (holds_cons a h.1.2.2.1.2.1.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))))))

theorem step290 (a : Nat → Bool) (h : Inputs a) : r290.eval a = true :=
  rup_sound r290 [r277, r12, r38, r24, r10] (by rfl) a (holds_cons a (step277 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.1.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_nil a))))))

theorem step291 (a : Nat → Bool) (h : Inputs a) : r291.eval a = true :=
  rup_sound r291 [r262, r83, r81, r8] (by rfl) a (holds_cons a (step262 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_nil a)))))

theorem step292 (a : Nat → Bool) (h : Inputs a) : r292.eval a = true :=
  rup_sound r292 [r277, r288, r289, r291, r262, r290, r61, r8, r38, r24, r161] (by rfl) a (holds_cons a (step277 a h) (holds_cons a (step288 a h) (holds_cons a (step289 a h) (holds_cons a (step291 a h) (holds_cons a (step262 a h) (holds_cons a (step290 a h) (holds_cons a h.1.2.1.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.1.1.2.1 (holds_cons a h.2.2.2.1.2.1.2.2 (holds_nil a))))))))))))

theorem step293 (a : Nat → Bool) (h : Inputs a) : r293.eval a = true :=
  rup_sound r293 [r288, r289, r277, r262, r291, r292, r29, r8, r12, r61] (by rfl) a (holds_cons a (step288 a h) (holds_cons a (step289 a h) (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a (step291 a h) (holds_cons a (step292 a h) (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.2.1.2.2.1.2.1 (holds_nil a)))))))))))

theorem step294 (a : Nat → Bool) (h : Inputs a) : r294.eval a = true :=
  rup_sound r294 [r293, r288, r289, r277, r262, r29, r8, r99, r12, r66, r75, r162] (by rfl) a (holds_cons a (step293 a h) (holds_cons a (step288 a h) (holds_cons a (step289 a h) (holds_cons a (step277 a h) (holds_cons a (step262 a h) (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.2.2.1.1.1.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.2.2.1.2.2.1 (holds_nil a)))))))))))))

theorem step295 (a : Nat → Bool) (h : Inputs a) : r295.eval a = true :=
  rup_sound r295 [r277, r288, r289, r293, r294, r6, r38, r8, r75, r12, r136, r90] (by rfl) a (holds_cons a (step277 a h) (holds_cons a (step288 a h) (holds_cons a (step289 a h) (holds_cons a (step293 a h) (holds_cons a (step294 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.2.2.1.1.1.2.2.2 (holds_cons a h.2.1.1.1.1.2.1 (holds_nil a)))))))))))))

theorem step296 (a : Nat → Bool) (h : Inputs a) : r296.eval a = true :=
  rup_sound r296 [r262, r295, r55, r277, r289, r19, r12, r38, r29, r10, r290, r47, r164] (by rfl) a (holds_cons a (step262 a h) (holds_cons a (step295 a h) (holds_cons a h.1.2.1.2.1.1.1 (holds_cons a (step277 a h) (holds_cons a (step289 a h) (holds_cons a h.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.2.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a (step290 a h) (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.2.2.2.1.2.2.2.2 (holds_nil a))))))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step296
