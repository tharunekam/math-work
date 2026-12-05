import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A154258.OddIndexGaps

open Nat

def lower (j : ℕ) : ℕ := fib (2*j+4) + fib (j+4)^2

def center (j : ℕ) : ℕ := fib (2*j+7)

def IsShift (v : ℕ) : Prop :=
  ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ (fib s % 2 = 1 ∨ fib t % 2 = 1) ∧
    v = fib s + fib t^2

private theorem doubling (j : ℕ) :
    center j = fib (j+4)^2 + fib (j+3)^2 := by
  unfold center
  rw [show 2*j+7=2*(j+3)+1 by omega,fib_two_mul_add_one]

private theorem even_four (j : ℕ) :
    fib (2*j+4) = fib (j+1)*fib (j+2) + fib (j+2)*fib (j+3) := by
  rw [show 2*j+4=(j+1)+(j+2)+1 by omega,fib_add]

private theorem even_six (j : ℕ) :
    fib (2*j+6) = fib (j+2)*fib (j+3) + fib (j+3)*fib (j+4) := by
  rw [show 2*j+6=(j+2)+(j+3)+1 by omega,fib_add]

theorem width (j : ℕ) : lower j + fib (j+1)^2 = center j := by
  have f₂ : fib (j+2) = fib j + fib (j+1) := fib_add_two
  have f₃ : fib (j+3) = fib (j+1) + fib (j+2) := fib_add_two (n := j+1)
  rw [lower,even_four,doubling,f₃,f₂]
  ring

private theorem compare_lower (j : ℕ) :
    fib (2*j+6) + fib (j+3)^2 + fib j * fib (j+3) = lower j := by
  have f₂ : fib (j+2) = fib j + fib (j+1) := fib_add_two
  have f₃ : fib (j+3) = fib (j+1) + fib (j+2) := fib_add_two (n := j+1)
  have f₄ : fib (j+4) = fib (j+2) + fib (j+3) := fib_add_two (n := j+2)
  rw [lower,even_four,even_six,f₄,f₃,f₂]
  ring

private theorem square_le {m n : ℕ} (h : m ≤ n) : m^2 ≤ n^2 := by
  simpa only [pow_two] using Nat.mul_le_mul h h

/-- Every Fibonacci shift, including those outside the parity restriction, lies
below the lower endpoint or above the odd-indexed Fibonacci boundary. -/
theorem gap (j s t : ℕ) (ht : 2 ≤ t) :
    fib s + fib t^2 ≤ lower j ∨ center j + 1 ≤ fib s + fib t^2 := by
  by_cases hsmall : t ≤ j+3
  · by_cases hs : s ≤ 2*j+6
    · left
      have h₁ := fib_mono hs
      have h₂ := square_le (fib_mono hsmall)
      have h₃ := compare_lower j
      omega
    · right
      have h₁ : center j ≤ fib s := fib_mono (by omega)
      have ht' := fib_pos.mpr (show 0 < t by omega)
      have h₂ : 0 < fib t^2 := pow_pos ht' _
      omega
  · by_cases heq : t = j+4
    · subst t
      by_cases hs : s ≤ 2*j+4
      · left
        exact Nat.add_le_add_right (fib_mono hs) _
      · right
        have h₁ := fib_mono (show 2*(j+2)+1 ≤ s by omega)
        rw [fib_two_mul_add_one] at h₁
        change fib (j+3)^2 + fib (j+2)^2 ≤ fib s at h₁
        have h₂ : 0 < fib (j+2)^2 := pow_pos (fib_pos.mpr (by omega)) _
        rw [doubling]
        omega
    · right
      have h₁ := square_le (fib_mono (show j+5 ≤ t by omega))
      have f₅ : fib (j+5) = fib (j+3) + fib (j+4) := fib_add_two (n := j+3)
      rw [f₅] at h₁
      have h₂ : 0 < fib (j+3)*fib (j+4) := Nat.mul_pos (fib_pos.mpr (by omega))
        (fib_pos.mpr (by omega))
      rw [doubling]
      have hs₀ := Nat.zero_le (fib s)
      nlinarith

private theorem period_three (n : ℕ) : fib (n+3)%2=fib n%2 := by
  have h : fib (n+3) = fib n + 2*fib (n+1) := by
    rw [show fib (n+3) = fib (n+1)+fib (n+2) from fib_add_two (n := n+1),fib_add_two]
    omega
  rw [h,Nat.add_mul_mod_self_left]

private theorem even_iff : ∀ n : ℕ, fib n%2=0 ↔ n%3=0
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by rw [period_three,Nat.add_mod_right]; exact even_iff n

theorem endpoints (j : ℕ) : IsShift (lower j) ∧ IsShift (center j+1) := by
  constructor
  · refine ⟨2*j+4,j+4,by omega,by omega,?_,rfl⟩
    by_cases h : fib (2*j+4)%2 = 0
    · right
      have h₁ := (even_iff _).1 h
      have h₂ : fib (j+4)%2 ≠ 0 := by
        intro bad
        have := (even_iff _).1 bad
        omega
      omega
    · left
      omega
  · refine ⟨2*j+7,2,by omega,by decide,Or.inr (by decide),?_⟩
    simp [center]

theorem consecutive (j z : ℕ) (h : IsShift z) :
    z ≤ lower j ∨ center j+1 ≤ z := by
  obtain ⟨s,t,_,ht,_,rfl⟩ := h
  exact gap j s t ht

#print axioms width
#print axioms gap
#print axioms endpoints
#print axioms consecutive

end A154258.OddIndexGaps
