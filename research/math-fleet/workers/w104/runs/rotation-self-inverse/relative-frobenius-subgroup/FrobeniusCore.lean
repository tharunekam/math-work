import Mathlib

/-! W104/W23 abstract Frobenius orbit core. The polynomial and finite-field
transfer remains separate; this file is a candidate pending kernel checks. -/

namespace MathFleet.W104.RelativeFrobenius

private theorem translate_ne {F : Type*} [Field F] (a : F) : a ≠ a+1 := by
  intro h
  have he : a+0=a+1 := by simpa only [add_zero] using h
  exact zero_ne_one (add_left_cancel he)

private theorem pair_cross {F : Type*} [Field F] {a b : F}
    (h2 : (1:F)+1=0) (h : b≠a) (h' : b≠a+1) :
    a≠b ∧ a≠b+1 ∧ a+1≠b ∧ a+1≠b+1 := by
  refine ⟨h.symm,?_,h'.symm,?_⟩
  · intro he
    apply h'
    calc
      b = (b+1)+1 := by rw [add_assoc,h2,add_zero]
      _ = a+1 := by rw [← he]
  · intro he
    exact h (add_right_cancel he).symm

theorem six_of_second_iterate {F : Type*} [Field F]
    (J : F ≃+* F) (f : F → F) (x y : F)
    (h2 : (1:F)+1=0) (comm : ∀ z, f (J z)=J (f z))
    (hy : J y=y) (hx : f x + f (x+1)=y)
    (h0 : J (J x)≠x) (h1 : J (J x)≠x+1) :
    ([x,x+1,J x,J x+1,J (J x),J (J x)+1] : List F).Nodup ∧
    f x+f (x+1)=y ∧
    f (J x)+f (J x+1)=y ∧
    f (J (J x))+f (J (J x)+1)=y := by
  have hj0 : J x≠x := by
    intro he
    apply h0
    rw [he,he]
  have hj1 : J x≠x+1 := by
    intro he
    apply h0
    calc
      J (J x)=J (x+1) := congrArg J he
      _=x := by rw [map_add,map_one,he,add_assoc,h2,add_zero]
  have hj20 : J (J x)≠J x := fun he => hj0 (J.injective he)
  have hj21 : J (J x)≠J x+1 := by
    intro he
    apply hj1
    apply J.injective
    simpa only [map_add,map_one] using he
  obtain ⟨h01,h02,h03,h04⟩ := pair_cross h2 hj0 hj1
  obtain ⟨h11,h12,h13,h14⟩ := pair_cross h2 h0 h1
  obtain ⟨h21,h22,h23,h24⟩ := pair_cross h2 hj20 hj21
  have step (z : F) (hz : f z+f (z+1)=y) :
      f (J z)+f (J z+1)=y := by
    calc
      f (J z)+f (J z+1)=J (f z+f (z+1)) := by
        rw [map_add,← comm,← comm,map_add,map_one]
      _=y := by rw [hz,hy]
  refine ⟨?_,hx,step x hx,step (J x) (step x hx)⟩
  simp [translate_ne,h01,h02,h03,h04,h11,h12,h13,h14,h21,h22,h23,h24]

end MathFleet.W104.RelativeFrobenius
#print axioms MathFleet.W104.RelativeFrobenius.six_of_second_iterate
