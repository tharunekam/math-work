module
prelude
public import W868Draft.SixRUPBlock01

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem step225 (a : Nat → Bool) (h : Inputs a) : r225.eval a = true :=
  rup_sound r225 [r38, r57, r76, r1] (by rfl) a (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))

theorem step226 (a : Nat → Bool) (h : Inputs a) : r226.eval a = true :=
  rup_sound r226 [r217, r38, r220, r224, r83, r225, r5, r56, r75, r1] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a (step220 a h) (holds_cons a (step224 a h) (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a (step225 a h) (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))))))))

theorem step227 (a : Nat → Bool) (h : Inputs a) : r227.eval a = true :=
  rup_sound r227 [r226, r217, r38, r83, r85, r5, r56, r102, r93, r75, r118] (by rfl) a (holds_cons a (step226 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.2.2.2.1.2.1 (holds_cons a h.1.2.2.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.1.2.1.2.2.1 (holds_nil a))))))))))))

theorem step228 (a : Nat → Bool) (h : Inputs a) : r228.eval a = true :=
  rup_sound r228 [r38, r56, r102, r93, r75, r0] (by rfl) a (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.2.1.2.1.1.2 (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_nil a)))))))

theorem step229 (a : Nat → Bool) (h : Inputs a) : r229.eval a = true :=
  rup_sound r229 [r0, r4, r103] (by rfl) a (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_nil a))))

theorem step230 (a : Nat → Bool) (h : Inputs a) : r230.eval a = true :=
  rup_sound r230 [r217, r226, r227, r228, r38, r229, r92, r5, r106, r103] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step226 a h) (holds_cons a (step227 a h) (holds_cons a (step228 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a (step229 a h) (holds_cons a h.2.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.2.1.1.2.2.1.2.2 (holds_cons a h.2.1.1.2.1.2.2.2 (holds_nil a)))))))))))

theorem step231 (a : Nat → Bool) (h : Inputs a) : r231.eval a = true :=
  rup_sound r231 [r217, r226, r227, r228, r38, r5, r4, r92] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step226 a h) (holds_cons a (step227 a h) (holds_cons a (step228 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a h.1.1.1.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.2.1.1.1.1.2.2.2 (holds_nil a)))))))))

theorem step232 (a : Nat → Bool) (h : Inputs a) : r232.eval a = true :=
  rup_sound r232 [r217, r231, r57, r76, r230] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step231 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.2.1.2.2.2.2 (holds_cons a (step230 a h) (holds_nil a))))))

theorem step233 (a : Nat → Bool) (h : Inputs a) : r233.eval a = true :=
  rup_sound r233 [r217, r38, r226, r232, r80, r89, r219, r228, r4] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.1.1.2.2.2.1.1 (holds_cons a (step226 a h) (holds_cons a (step232 a h) (holds_cons a h.1.2.2.2.1.2.2.1 (holds_cons a h.2.1.1.1.1.1.2 (holds_cons a (step219 a h) (holds_cons a (step228 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_nil a))))))))))

theorem step234 (a : Nat → Bool) (h : Inputs a) : r234.eval a = true :=
  rup_sound r234 [r4, r7, r2, r64] (by rfl) a (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_nil a)))))

theorem step235 (a : Nat → Bool) (h : Inputs a) : r235.eval a = true :=
  rup_sound r235 [r233, r217, r4, r234, r45, r46, r169, r12, r64] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.1.1.1.2.2.2 (holds_cons a (step234 a h) (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a h.2.2.2.2.1.2.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_nil a))))))))))

theorem step236 (a : Nat → Bool) (h : Inputs a) : r236.eval a = true :=
  rup_sound r236 [r233, r217, r17, r46, r12] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a h.1.1.1.2.2.1.2.1 (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_nil a))))))

theorem step237 (a : Nat → Bool) (h : Inputs a) : r237.eval a = true :=
  rup_sound r237 [r235, r233, r236, r7, r26, r64, r12] (by rfl) a (holds_cons a (step235 a h) (holds_cons a (step233 a h) (holds_cons a (step236 a h) (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.1.2.1.2.2.2.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_nil a))))))))

theorem step238 (a : Nat → Bool) (h : Inputs a) : r238.eval a = true :=
  rup_sound r238 [r235, r233, r217, r237, r27, r45, r7] (by rfl) a (holds_cons a (step235 a h) (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step237 a h) (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_nil a))))))))

theorem step239 (a : Nat → Bool) (h : Inputs a) : r239.eval a = true :=
  rup_sound r239 [r7, r11, r17] (by rfl) a (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_nil a))))

theorem step240 (a : Nat → Bool) (h : Inputs a) : r240.eval a = true :=
  rup_sound r240 [r233, r217, r235, r238, r239, r26, r27, r12, r174, r17] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step235 a h) (holds_cons a (step238 a h) (holds_cons a (step239 a h) (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.2.2.2.2.2.2.1 (holds_cons a h.1.1.1.2.2.1.2.1 (holds_nil a)))))))))))

theorem step241 (a : Nat → Bool) (h : Inputs a) : r241.eval a = true :=
  rup_sound r241 [r217, r75, r233, r102, r99, r12] (by rfl) a (holds_cons a (step217 a h) (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step233 a h) (holds_cons a h.2.1.1.2.1.2.2.1 (holds_cons a h.2.1.1.2.1.1.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_nil a)))))))

theorem step242 (a : Nat → Bool) (h : Inputs a) : r242.eval a = true :=
  rup_sound r242 [r233, r217, r75, r241, r11, r93, r90, r12] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a (step241 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.1.2.1 (holds_cons a h.1.1.1.2.1.1.2 (holds_nil a)))))))))

theorem step243 (a : Nat → Bool) (h : Inputs a) : r243.eval a = true :=
  rup_sound r243 [r59, r46, r21, r2] (by rfl) a (holds_cons a h.1.2.1.2.1.2.2.2 (holds_cons a h.1.2.1.1.1.2.1 (holds_cons a h.1.1.1.2.2.2.2.2 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))

theorem step244 (a : Nat → Bool) (h : Inputs a) : r244.eval a = true :=
  rup_sound r244 [r217, r242, r240, r59, r233, r243, r12, r45, r22, r2] (by rfl) a (holds_cons a (step217 a h) (holds_cons a (step242 a h) (holds_cons a (step240 a h) (holds_cons a h.1.2.1.2.1.2.2.2 (holds_cons a (step233 a h) (holds_cons a (step243 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.2.1.1.1.1.2 (holds_cons a h.1.1.2.1.1.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))

theorem step245 (a : Nat → Bool) (h : Inputs a) : r245.eval a = true :=
  rup_sound r245 [r59, r40, r27, r2] (by rfl) a (holds_cons a h.1.2.1.2.1.2.2.2 (holds_cons a h.1.1.2.2.2.1.2.2 (holds_cons a h.1.1.2.1.2.1.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))

theorem step246 (a : Nat → Bool) (h : Inputs a) : r246.eval a = true :=
  rup_sound r246 [r233, r217, r242, r240, r59, r244, r11, r245, r12, r26, r41, r2] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step242 a h) (holds_cons a (step240 a h) (holds_cons a h.1.2.1.2.1.2.2.2 (holds_cons a (step244 a h) (holds_cons a h.1.1.1.2.1.1.1 (holds_cons a (step245 a h) (holds_cons a h.1.1.1.2.1.1.2 (holds_cons a h.1.1.2.1.1.2.2.2 (holds_cons a h.1.1.2.2.2.2.1 (holds_cons a h.1.1.1.1.1.2.1 (holds_nil a)))))))))))))

theorem step247 (a : Nat → Bool) (h : Inputs a) : r247.eval a = true :=
  rup_sound r247 [r233, r217, r246, r57, r79, r97, r7, r37, r75, r0, r93, r90, r132] (by rfl) a (holds_cons a (step233 a h) (holds_cons a (step217 a h) (holds_cons a (step246 a h) (holds_cons a h.1.2.1.2.1.2.1 (holds_cons a h.1.2.2.2.1.2.1 (holds_cons a h.2.1.1.1.2.2.2.1 (holds_cons a h.1.1.1.1.2.1.2.2 (holds_cons a h.1.1.2.2.1.2.2.2 (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.1.1.1.1.1.1.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.1.2.1 (holds_cons a h.2.2.1.1.1.1.1 (holds_nil a))))))))))))))

theorem step248 (a : Nat → Bool) (h : Inputs a) : r248.eval a = true :=
  rup_sound r248 [r75, r93, r90, r1] (by rfl) a (holds_cons a h.1.2.2.1.2.2.2.1 (holds_cons a h.2.1.1.1.2.1.1 (holds_cons a h.2.1.1.1.1.2.1 (holds_cons a h.1.1.1.1.1.1.2 (holds_nil a)))))

end W868.SixRUP

#print axioms W868.SixRUP.step248
