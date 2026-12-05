import Init.Data.Int.Lemmas

namespace W122.ChebyshevMarks

def coefficient (b : Nat) := 144*b^3+144*b^2+45*b+4
def fourth (b : Nat) := 36*b^2+36*b+11
def value (b x : Nat) := (1+4*x)*(1+b*x)*(1+coefficient b*x)

theorem mark_two (b : Nat) : value b 2=((6*b+3)*(12*b+3))^2 := by
  unfold value coefficient
  grind

theorem mark_three (b z : Nat) (h : 4*(6*b+2)^2=13*z^2+3) :
    value b 3=(13*(3*b+1)*z)^2 := by
  have hz : 144*b^2+96*b+13=13*z^2 := by grind
  have hf : 1+coefficient b*3=(3*b+1)*(144*b^2+96*b+13) := by
    unfold coefficient
    grind
  unfold value
  rw [hf,hz]
  grind

theorem mark_six (b : Nat) : value b 6=(5*(6*b+1)*(12*b+5))^2 := by
  unfold value coefficient
  grind

theorem mark_fourth (b : Nat) :
    value b (fourth b)=((1+4*fourth b)*(1+b*fourth b))^2 := by
  have hc : coefficient b=4+b+4*b*fourth b := by
    unfold coefficient fourth
    grind
  unfold value
  rw [hc]
  grind

theorem four_positive_inputs (b z : Nat) (hb : 4<b)
    (h : 4*(6*b+2)^2=13*z^2+3) :
    0<4 ∧ 4<b ∧ b<coefficient b ∧ 0<2 ∧ 2<3 ∧ 3<6 ∧ 6<fourth b ∧
    (∃ y : Nat, value b 2=y^2) ∧ (∃ y : Nat, value b 3=y^2) ∧
    (∃ y : Nat, value b 6=y^2) ∧ (∃ y : Nat, value b (fourth b)=y^2) := by
  refine ⟨by decide, hb, ?_, by decide, by decide, by decide, ?_,
    ⟨_,mark_two b⟩, ⟨_,mark_three b z h⟩, ⟨_,mark_six b⟩, ⟨_,mark_fourth b⟩⟩
  · unfold coefficient
    grind
  · unfold fourth
    grind

theorem step (b z : Nat) (h : 4*(6*b+2)^2=13*z^2+3) :
    4*(6*(649*b+195*z+216)+2)^2=13*(2160*b+649*z+720)^2+3 := by
  have heq : 4*(6*(649*b+195*z+216)+2)^2+13*z^2 =
      4*(6*b+2)^2+13*(2160*b+649*z+720)^2 := by grind
  grind

def orbit : Nat → Nat × Nat
  | 0 => (21,71)
  | k+1 =>
    let p := orbit k
    (649*p.1+195*p.2+216, 2160*p.1+649*p.2+720)

theorem orbit_valid (k : Nat) :
    4 < (orbit k).1 ∧ 4*(6*(orbit k).1+2)^2 = 13*(orbit k).2^2+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 4 < 649*(orbit k).1+195*(orbit k).2+216 ∧ _
    exact ⟨by omega,step _ _ ih.2⟩

theorem orbit_increases (k : Nat) : (orbit k).1 < (orbit (k+1)).1 := by
  change (orbit k).1 < 649*(orbit k).1+195*(orbit k).2+216
  omega

#print axioms four_positive_inputs
#print axioms orbit_valid
#print axioms orbit_increases
end W122.ChebyshevMarks
