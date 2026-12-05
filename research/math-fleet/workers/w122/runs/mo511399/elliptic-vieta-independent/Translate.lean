import Vieta

namespace MO511399.Translate
open Vieta

theorem first_arm_only {a b c k x : Int} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (h : delta a b c=k*a*b*c) (hx : a*b*x=c-a-b) :
    a=1 ∧ b=k+4 ∧ c=(k+3)^2 ∧ x=k+1 := by
  let t := k*a*b+2*a+2*b-c
  have ⟨ht,htb⟩ := mutation_decreases ha hab (Int.le_of_lt hbc) h
  have fac : a*b*(x-k)=a+b-t := by unfold t; grind
  have ab := Int.mul_pos ha (show 0<b by omega)
  have xm : 0<x-k := by
    apply Int.lt_of_mul_lt_mul_left (a:=a*b)
    · grind
    · omega
  have pos := Int.mul_nonneg (show 0≤x-k-1 by omega) (Int.le_of_lt ab)
  have a₁ : a=1 := by
    by_cases hl : 2≤a
    · have e := Int.mul_nonneg (show 0≤a-2 by omega) (show 0≤b-1 by omega)
      dsimp [t] at fac
      grind
    · omega
  subst a
  have x₁ : x=k+1 := by
    by_cases h' : 2≤x-k
    · have e := Int.mul_nonneg (show 0≤x-k-2 by omega) (show 0≤b by omega)
      dsimp [t] at fac
      grind
    · omega
  have t₁ : t=1 := by grind
  have hc := mutation_product h
  change c*t=(1-b)^2 at hc
  have hs := mutation_preserves h
  change delta 1 b t=k*1*b*t at hs
  rw [t₁] at hs
  have hp : delta 1 1 b=k*1*1*b := by unfold delta at *; grind
  have b₁ := terminal_pair (show 0<b by omega) hp
  grind

#print axioms first_arm_only
end MO511399.Translate
