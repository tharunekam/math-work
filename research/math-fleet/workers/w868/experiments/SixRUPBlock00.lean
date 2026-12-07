module
prelude
public import W868Draft.SixRUPData

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step177 (a : Nat → Bool) (h : Inputs a) : r177.eval a = true :=
  rup_sound r177 [r14, r13, r12, r64, r66, r5, r9, r8, r15] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.2.2.1.1.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.1.2.1.2.2.2 (holds_nil a))))))))))

theorem step178 (a : Nat → Bool) (h : Inputs a) : r178.eval a = true :=
  rup_sound r178 [r14, r99, r9, r8, r41] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.2.2.2.2.1 (holds_nil a))))))

theorem step179 (a : Nat → Bool) (h : Inputs a) : r179.eval a = true :=
  rup_sound r179 [r14, r177, r178, r26, r99, r2, r166, r41] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a (step177 a h) (holds_cons a (step178 a h) (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.2.2.2.2.1.1.2.1 (holds_cons a h.1.1.2.2.2.2.1 (holds_nil a)))))))))

theorem step180 (a : Nat → Bool) (h : Inputs a) : r180.eval a = true :=
  rup_sound r180 [r14, r177, r99, r178, r26, r179, r64, r4, r168, r41] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a (step177 a h) (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a (step178 a h) (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a (step179 a h) (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.2.2.2.1.2.1 (holds_cons a h.1.1.2.2.2.2.1 (holds_nil a)))))))))))

theorem step181 (a : Nat → Bool) (h : Inputs a) : r181.eval a = true :=
  rup_sound r181 [r14, r180, r97, r9, r8, r43] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a (step180 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_nil a)))))))

theorem step182 (a : Nat → Bool) (h : Inputs a) : r182.eval a = true :=
  rup_sound r182 [r14, r180, r181, r28, r97, r178, r3, r156, r43] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a (step180 a h) (holds_cons a (step181 a h) (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step178 a h) (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.2.2.1.1.2.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_nil a))))))))))

theorem step183 (a : Nat → Bool) (h : Inputs a) : r183.eval a = true :=
  rup_sound r183 [r14, r180, r97, r178, r181, r28, r182, r66, r1, r154, r43] (by rfl) a (holds_cons a h.1.1.1.2.1.2.2.1 (holds_cons a (step180 a h) (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a (step178 a h) (holds_cons a (step181 a h) (holds_cons a h.1.1.2.1.2.1.2.1 (holds_cons a (step182 a h) (holds_cons a h.1.2.2.1.1.1.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_cons a h.2.2.2.1.1.1.1 (holds_cons a h.1.1.2.2.2.2.2.2 (holds_nil a))))))))))))

theorem step184 (a : Nat → Bool) (h : Inputs a) : r184.eval a = true :=
  rup_sound r184 [r85, r97, r9, r34, r99, r93, r3] (by rfl) a (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_nil a))))))))

theorem step185 (a : Nat → Bool) (h : Inputs a) : r185.eval a = true :=
  rup_sound r185 [r184, r99, r93, r13] (by rfl) a (holds_cons a (step184 a h) (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_nil a)))))

theorem step186 (a : Nat → Bool) (h : Inputs a) : r186.eval a = true :=
  rup_sound r186 [r185, r9, r184, r13, r5, r22] (by rfl) a (holds_cons a (step185 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a (step184 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_nil a)))))))

theorem step187 (a : Nat → Bool) (h : Inputs a) : r187.eval a = true :=
  rup_sound r187 [r183, r185, r184, r9, r186, r60, r41, r171, r2, r22] (by rfl) a (holds_cons a (step183 a h) (holds_cons a (step185 a h) (holds_cons a (step184 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a (step186 a h) (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.1.2.2.2.2.1 (holds_cons a h.2.2.2.2.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_nil a)))))))))))

theorem step188 (a : Nat → Bool) (h : Inputs a) : r188.eval a = true :=
  rup_sound r188 [r60, r41, r26, r2] (by rfl) a (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.1.2.2.2.2.1 (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))

theorem step189 (a : Nat → Bool) (h : Inputs a) : r189.eval a = true :=
  rup_sound r189 [r187, r183, r185, r184, r188, r13, r64, r22, r45, r2] (by rfl) a (holds_cons a (step187 a h) (holds_cons a (step183 a h) (holds_cons a (step185 a h) (holds_cons a (step184 a h) (holds_cons a (step188 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step190 (a : Nat → Bool) (h : Inputs a) : r190.eval a = true :=
  rup_sound r190 [r189, r187, r183, r185, r184, r13, r64, r45, r172] (by rfl) a (holds_cons a (step189 a h) (holds_cons a (step187 a h) (holds_cons a (step183 a h) (holds_cons a (step185 a h) (holds_cons a (step184 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.2.2.2.2.2.1.2.1 (holds_nil a))))))))))

theorem step191 (a : Nat → Bool) (h : Inputs a) : r191.eval a = true :=
  rup_sound r191 [r183, r184, r185, r187, r189, r190, r26, r4, r64, r45, r2] (by rfl) a (holds_cons a (step183 a h) (holds_cons a (step184 a h) (holds_cons a (step185 a h) (holds_cons a (step187 a h) (holds_cons a (step189 a h) (holds_cons a (step190 a h) (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a))))))))))))

theorem step192 (a : Nat → Bool) (h : Inputs a) : r192.eval a = true :=
  rup_sound r192 [r7, r45, r4, r11, r16] (by rfl) a (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.1.2.2.1.1 (holds_nil a))))))

theorem step193 (a : Nat → Bool) (h : Inputs a) : r193.eval a = true :=
  rup_sound r193 [r192, r93, r72, r11] (by rfl) a (holds_cons a (step192 a h) (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_nil a)))))

theorem step194 (a : Nat → Bool) (h : Inputs a) : r194.eval a = true :=
  rup_sound r194 [r191, r183, r193, r13, r45, r93, r7] (by rfl) a (holds_cons a (step191 a h) (holds_cons a (step183 a h) (holds_cons a (step193 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))

theorem step195 (a : Nat → Bool) (h : Inputs a) : r195.eval a = true :=
  rup_sound r195 [r194, r191, r183, r13, r22, r45, r93, r170] (by rfl) a (holds_cons a (step194 a h) (holds_cons a (step191 a h) (holds_cons a (step183 a h) (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.2.2.2.1.2.2.2 (holds_nil a)))))))))

theorem step196 (a : Nat → Bool) (h : Inputs a) : r196.eval a = true :=
  rup_sound r196 [r191, r183, r194, r195, r60, r11, r22, r45, r93, r2] (by rfl) a (holds_cons a (step191 a h) (holds_cons a (step183 a h) (holds_cons a (step194 a h) (holds_cons a (step195 a h) (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step197 (a : Nat → Bool) (h : Inputs a) : r197.eval a = true :=
  rup_sound r197 [r196, r191, r183, r11, r22, r93, r165] (by rfl) a (holds_cons a (step196 a h) (holds_cons a (step191 a h) (holds_cons a (step183 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.2.2.2.1.1.1 (holds_nil a))))))))

theorem step198 (a : Nat → Bool) (h : Inputs a) : r198.eval a = true :=
  rup_sound r198 [r196, r183, r197, r60, r13, r22, r93, r5] (by rfl) a (holds_cons a (step196 a h) (holds_cons a (step183 a h) (holds_cons a (step197 a h) (holds_cons a h.1.2.1.2.2.1.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_nil a)))))))))

theorem step199 (a : Nat → Bool) (h : Inputs a) : r199.eval a = true :=
  rup_sound r199 [r191, r183, r196, r198, r9, r93, r13, r11, r72] (by rfl) a (holds_cons a (step191 a h) (holds_cons a (step183 a h) (holds_cons a (step196 a h) (holds_cons a (step198 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.2.1.2.1 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_nil a))))))))))

theorem step200 (a : Nat → Bool) (h : Inputs a) : r200.eval a = true :=
  rup_sound r200 [r183, r199, r85, r191, r9, r34, r93, r3, r142, r72] (by rfl) a (holds_cons a (step183 a h) (holds_cons a (step199 a h) (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a (step191 a h) (holds_cons a h.1.1.1.1.2.2.2.1 (holds_cons a h.1.1.2.2.1.1.2 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.1 (holds_cons a h.2.2.1.1.2.2.2.2 (holds_cons a h.1.2.2.1.2.1.2.1 (holds_nil a)))))))))))

end W868.SixRUP

#print axioms W868.SixRUP.step200
