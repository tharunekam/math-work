module
prelude
public import W868Draft.SixRUPBlock00

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step201 (a : Nat → Bool) (h : Inputs a) : r201.eval a = true :=
  rup_sound r201 [r183, r191, r199, r85, r200, r51, r7, r34, r93, r144, r0, r72] (by rfl) a (holds_cons a (step183 a h) (holds_cons a (step191 a h) (holds_cons a (step199 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step200 a h) (holds_cons a h.1.2.1.1.2.1.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.2.1.2.1.1.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_nil a)))))))))))))

theorem step202 (a : Nat → Bool) (h : Inputs a) : r202.eval a = true :=
  rup_sound r202 [r184, r85, r201, r89, r51, r70, r0, r34, r32, r147] (by rfl) a (holds_cons a (step184 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step201 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.1.1.2.1.2.2 (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.2.2.1.2.1.2.2.2 (holds_nil a)))))))))))

theorem step203 (a : Nat → Bool) (h : Inputs a) : r203.eval a = true :=
  rup_sound r203 [r201, r85, r184, r202, r9, r34, r93, r3, r53, r72, r0] (by rfl) a (holds_cons a (step201 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step184 a h) (holds_cons a (step202 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))))))

theorem step204 (a : Nat → Bool) (h : Inputs a) : r204.eval a = true :=
  rup_sound r204 [r203, r201, r9, r93, r185, r13, r53, r72, r148] (by rfl) a (holds_cons a (step203 a h) (holds_cons a (step201 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a (step185 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.2.2.1.2.2.1.1 (holds_nil a))))))))))

theorem step205 (a : Nat → Bool) (h : Inputs a) : r205.eval a = true :=
  rup_sound r205 [r203, r201, r204, r83, r13, r22, r93, r5] (by rfl) a (holds_cons a (step203 a h) (holds_cons a (step201 a h) (holds_cons a (step204 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_nil a)))))))))

theorem step206 (a : Nat → Bool) (h : Inputs a) : r206.eval a = true :=
  rup_sound r206 [r201, r203, r205, r89, r13, r83, r32, r4, r185, r53, r72, r0] (by rfl) a (holds_cons a (step201 a h) (holds_cons a (step203 a h) (holds_cons a (step205 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a (step185 a h) (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))))))))

theorem step207 (a : Nat → Bool) (h : Inputs a) : r207.eval a = true :=
  rup_sound r207 [r206, r201, r89, r13, r83, r32, r4, r99, r53, r146] (by rfl) a (holds_cons a (step206 a h) (holds_cons a (step201 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.2.2.1.2.1.2.2.1 (holds_nil a)))))))))))

theorem step208 (a : Nat → Bool) (h : Inputs a) : r208.eval a = true :=
  rup_sound r208 [r99, r53, r6] (by rfl) a (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_nil a))))

theorem step209 (a : Nat → Bool) (h : Inputs a) : r209.eval a = true :=
  rup_sound r209 [r207, r206, r201, r9, r208, r13, r47, r160, r6, r66] (by rfl) a (holds_cons a (step207 a h) (holds_cons a (step206 a h) (holds_cons a (step201 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a (step208 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.2.2.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.2.2.1.1.1.1 (holds_nil a)))))))))))

theorem step210 (a : Nat → Bool) (h : Inputs a) : r210.eval a = true :=
  rup_sound r210 [r206, r201, r207, r209, r83, r13, r24, r5, r47, r1, r158, r66] (by rfl) a (holds_cons a (step206 a h) (holds_cons a (step201 a h) (holds_cons a (step207 a h) (holds_cons a (step209 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.2.2.1.1.2.2.2 (holds_cons a h.1.2.2.1.1.1.1 (holds_nil a)))))))))))))

theorem step211 (a : Nat → Bool) (h : Inputs a) : r211.eval a = true :=
  rup_sound r211 [r28, r43, r1] (by rfl) a (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a))))

theorem step212 (a : Nat → Bool) (h : Inputs a) : r212.eval a = true :=
  rup_sound r212 [r62, r83, r211, r10, r24, r47, r1] (by rfl) a (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a (step211 a h) (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.2.1.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a))))))))

theorem step213 (a : Nat → Bool) (h : Inputs a) : r213.eval a = true :=
  rup_sound r213 [r201, r206, r210, r212, r62, r83, r10, r153, r24] (by rfl) a (holds_cons a (step201 a h) (holds_cons a (step206 a h) (holds_cons a (step210 a h) (holds_cons a (step212 a h) (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.2.2.1.2.2.2.2.2 (holds_cons a h.1.1.2.1.1.2.1 (holds_nil a))))))))))

theorem step214 (a : Nat → Bool) (h : Inputs a) : r214.eval a = true :=
  rup_sound r214 [r210, r206, r201, r83, r62, r212, r213, r43, r1, r159, r24] (by rfl) a (holds_cons a (step210 a h) (holds_cons a (step206 a h) (holds_cons a (step201 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.1.2.2.1.2.2 (holds_cons a (step212 a h) (holds_cons a (step213 a h) (holds_cons a h.1.1.2.2.2.2.2.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.2.2.1.2.1.1 (holds_cons a h.1.1.2.1.1.2.1 (holds_nil a))))))))))))

theorem step215 (a : Nat → Bool) (h : Inputs a) : r215.eval a = true :=
  rup_sound r215 [r208, r28, r3, r47, r66, r1] (by rfl) a (holds_cons a (step208 a h) (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.2.2.1.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))))

theorem step216 (a : Nat → Bool) (h : Inputs a) : r216.eval a = true :=
  rup_sound r216 [r210, r206, r201, r214, r9, r208, r215, r6, r47, r3, r10, r18] (by rfl) a (holds_cons a (step210 a h) (holds_cons a (step206 a h) (holds_cons a (step201 a h) (holds_cons a (step214 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a (step208 a h) (holds_cons a (step215 a h) (holds_cons a h.1.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.1.1.2.2.1.2.2 (holds_nil a)))))))))))))

theorem step217 (a : Nat → Bool) (h : Inputs a) : r217.eval a = true :=
  rup_sound r217 [r201, r206, r210, r216, r89, r97, r70, r10, r83, r32, r141, r0, r53] (by rfl) a (holds_cons a (step201 a h) (holds_cons a (step206 a h) (holds_cons a (step210 a h) (holds_cons a (step216 a h) (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.2.2.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.2.2.2 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.1.2.1.2.2.2.2 (holds_cons a h.2.2.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.2.1.1.2.2.2.1 (holds_nil a))))))))))))))

theorem step218 (a : Nat → Bool) (h : Inputs a) : r218.eval a = true :=
  rup_sound r218 [r89, r80, r38, r56, r75, r99, r0] (by rfl) a (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))

theorem step219 (a : Nat → Bool) (h : Inputs a) : r219.eval a = true :=
  rup_sound r219 [r89, r80, r38, r57, r76, r97, r0] (by rfl) a (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))

theorem step220 (a : Nat → Bool) (h : Inputs a) : r220.eval a = true :=
  rup_sound r220 [r217, r38, r80, r89, r219, r4, r56, r75, r218, r120] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a (step219 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step218 a h) (holds_cons a h.2.1.2.1.2.2.2.2 (holds_nil a)))))))))))

theorem step221 (a : Nat → Bool) (h : Inputs a) : r221.eval a = true :=
  rup_sound r221 [r38, r56, r75, r1, r92, r99, r0] (by rfl) a (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a))))))))

theorem step222 (a : Nat → Bool) (h : Inputs a) : r222.eval a = true :=
  rup_sound r222 [r217, r108, r4, r57] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.2.1.1.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.1.2.1.2.1 (holds_nil a)))))

theorem step223 (a : Nat → Bool) (h : Inputs a) : r223.eval a = true :=
  rup_sound r223 [r217, r220, r221, r38, r222, r92, r1, r5, r57] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step220 a h) (holds_cons a (step221 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a (step222 a h) (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_nil a))))))))))

theorem step224 (a : Nat → Bool) (h : Inputs a) : r224.eval a = true :=
  rup_sound r224 [r220, r217, r38, r221, r223, r76, r5, r4, r92] (by rfl) a (holds_cons a (step220 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a (step221 a h) (holds_cons a (step223 a h) (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_nil a))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step224
