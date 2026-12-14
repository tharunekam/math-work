import Mathlib

namespace Fleet661EisensteinGrouped

def normForm (a b : ℤ) : ℤ := a*a - a*b + b*b

theorem norm_mul (a b c d : ℤ) :
    normForm (a*c-b*d) (a*d+b*c-b*d) =
      normForm a b * normForm c d := by
  unfold normForm
  ring

theorem norm_add (a b c d : ℤ) :
    normForm (a+c) (b+d) =
      normForm a b + normForm c d + (2*a*c-a*d-b*c+2*b*d) := by
  unfold normForm
  ring

theorem norm_conj (a b : ℤ) :
    normForm (a-b) (-b) = normForm a b := by
  unfold normForm
  ring

theorem norm_mod_two_zero (a b : ZMod 2) :
    a*a - a*b + b*b = 0 ↔ a = 0 ∧ b = 0 := by
  have cases2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
    have hx := ZMod.val_lt x
    have hv : x.val = 0 ∨ x.val = 1 := by omega
    rcases hv with h0 | h1
    · left
      calc x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
           _ = 0 := by simp [h0]
    · right
      calc x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
           _ = 1 := by simp [h1]
  rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp

theorem inner_seed_norms :
    normForm 10 1 = 91 ∧ normForm 9 (-1) = 91 := by
  norm_num [normForm]

theorem grouped_winner_norms :
    normForm (-163) 102 = 53599 ∧
    normForm (-122) 145 = 53599 ∧
    normForm (-267) (-145) = 53599 ∧
    normForm (-265) (-102) = 53599 := by
  norm_num [normForm]

theorem energy_arithmetic (m : ℚ) :
    m^2 + m*(m-1) + 4*(m*(m-1)*(m-2)/6) = (2*m^3+m)/3 := by
  ring

theorem fingerprint_norm_roots (a b c d : ℤ)
    (hs : a+b=c+d) (hp : a*b=c*d) :
    (a-c)*(a-d)=0 := by
  calc
    (a-c)*(a-d) = a*a-a*(c+d)+c*d := by ring
    _ = a*a-a*(a+b)+a*b := by rw [← hs, ← hp]
    _ = 0 := by ring

end Fleet661EisensteinGrouped
