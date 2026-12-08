import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Cross999763Root
import Cross999763Residual

namespace A154258.SharedQuadraticResidual

/-- The two squares differ by the same literal Fibonacci increment as the ordinary coordinates. -/
theorem squared_gap (j : ℕ) :
    Nat.fib (j+2)^2 = Nat.fib j^2 + Nat.fib (2*j+2) := by
  have h := Nat.fib_add j (j+1)
  have e : j+(j+1)+1 = 2*j+2 := by omega
  rw [e] at h
  change Nat.fib (2*j+2) = Nat.fib j * Nat.fib (j+1) +
    Nat.fib (j+1) * Nat.fib (j+2) at h
  rw [h, Nat.fib_add_two]
  ring

def OriginalWitness (n p s t : ℕ) : Prop :=
  Nat.Prime p ∧ p%2=1 ∧ s>1 ∧ t>1 ∧ (Nat.fib s%2=1 ∨ Nat.fib t%2=1) ∧
    p+Nat.fib s+Nat.fib t^2=n

theorem complete_lines {m : ℕ} (hp : Nat.Prime (m^2+144)) :
    (∀ j, 1<j → OriginalWitness (m^2+Nat.fib 13+Nat.fib j^2) (m^2+144) 11 j) ∧
    (∀ j, 1<j → OriginalWitness (m^2+Nat.fib 14+Nat.fib j^2) (m^2+144) 13 j) ∧
    (∀ i, 1<i → OriginalWitness (m^2+Nat.fib i+Nat.fib 7^2) (m^2+144) i 5) := by
  have odd : (m^2+144)%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h11 : Nat.fib 11=89 := by decide +kernel
  have h13 : Nat.fib 13=233 := by decide +kernel
  have h14 : Nat.fib 14=377 := by decide +kernel
  have h5 : Nat.fib 5=5 := by decide +kernel
  have h7 : Nat.fib 7=13 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    refine ⟨hp, odd, by decide, hj, Or.inl (by decide +kernel), ?_⟩
    rw [h11, h13]
    omega
  · intro j hj
    refine ⟨hp, odd, by decide, hj, Or.inl (by decide +kernel), ?_⟩
    rw [h13, h14]
    omega
  · intro i hi
    refine ⟨hp, odd, hi, by decide, Or.inr (by decide +kernel), ?_⟩
    rw [h5, h7]
    omega

theorem explicitly_prime_cross :
    Nat.Prime 999763 ∧ Nat.Prime 999526056313 ∧
    (∀ j, 1<j → OriginalWitness (999763^2+Nat.fib 13+Nat.fib j^2) 999526056313 11 j) ∧
    (∀ j, 1<j → OriginalWitness (999763^2+Nat.fib 14+Nat.fib j^2) 999526056313 13 j) ∧
    (∀ i, 1<i → OriginalWitness (999763^2+Nat.fib i+Nat.fib 7^2) 999526056313 i 5) := by
  exact ⟨A154258.Cross999763Root.certified, A154258.Cross999763Residual.certified,
    complete_lines (m:=999763) A154258.Cross999763Residual.certified⟩

#print axioms squared_gap
#print axioms complete_lines
#print axioms explicitly_prime_cross
end A154258.SharedQuadraticResidual
