import Mathlib

namespace Erdos132.FiveChartGeometry

/-- Codes for the four norm banks in the quadratic residue plane. -/
def normCode (i : Fin 25) : ℕ :=
  ((i.val % 5)^2 + 2*(i.val/5)^2) % 5

def tangentCode (u v : Fin 5) (i : Fin 25) : ℕ :=
  (2*(i.val % 5)*(i.val/5)*u.val + 4*(i.val/5)^2*v.val) % 5

def bankValues (u v : Fin 5) (h : Fin 4) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 25)).filter
    (fun i => normCode i = h.val+1)).image (tangentCode u v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem affine_spectrum :
    ∀ u v : Fin 5, (u ≠ 0 ∨ v ≠ 0) →
      (∀ h : Fin 4, (bankValues u v h).card = 2) ∨
      (∀ h : Fin 4, (bankValues u v h).card = 3) := by
  decide +kernel

private theorem three_in_a_fibre :
    ∀ f : Fin 5 → Bool, ∃ i j k : Fin 5,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i = f j ∧ f i = f k := by
  decide +kernel

/-- Five distinct points on a physical circle have at least three distances
from any other center. Rotate the second center to the horizontal axis. -/
theorem translated_circle (X Y : Fin 5 → ℝ) (w R : ℝ) (hw : w ≠ 0)
    (distinct : Function.Injective (fun i => (X i,Y i)))
    (circle : ∀ i, (X i)^2+(Y i)^2 = R) (f : Fin 5 → Bool) (hue : Bool → ℝ)
    (two : ∀ i, (X i+w)^2+(Y i)^2 = hue (f i)) : False := by
  have sameX (a b : Fin 5) (color : f a = f b) : X a = X b := by
    have e := two a
    rw [color] at e
    have p : (2*w)*(X a-X b) = 0 := by
      nlinarith [two b, circle a, circle b]
    exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (mul_ne_zero (by norm_num) hw))
  have opposite (a b : Fin 5) (different : a ≠ b) (color : f a = f b) :
      Y a = -Y b := by
    have x := sameX a b color
    have u := circle a
    rw [x] at u
    have p : (Y a-Y b)*(Y a+Y b) = 0 := by nlinarith [circle b]
    rcases mul_eq_zero.mp p with p | p
    · exact False.elim (different (distinct (Prod.ext x (sub_eq_zero.mp p))))
    · linarith
  obtain ⟨i,j,k,hij,hik,hjk,h₁,h₂⟩ := three_in_a_fibre f
  have y₁ := opposite i j hij h₁
  have y₂ := opposite i k hik h₂
  have x := sameX j k (h₁.symm.trans h₂)
  exact hjk (distinct (Prod.ext x (by linarith)))

#print axioms affine_spectrum
#print axioms translated_circle
end Erdos132.FiveChartGeometry
