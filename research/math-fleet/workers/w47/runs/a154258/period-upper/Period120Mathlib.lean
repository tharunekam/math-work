module

public import Period120Residuals
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity

public section

namespace A154258.Period120

theorem fibPair_eq_standard (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibPair,ih]
    change (Nat.fib (n+1),Nat.fib n + Nat.fib (n+1)) = (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

theorem standard_modulus : (Nat.fib 120).gcd (Nat.fib 121-1) = 1548008755920 := by
  simpa only [modulus, fibPair_eq_standard] using factor_data.2.1

/-- A finite set of distinct residuals each gives an admissible Fibonacci
representation and is odd, positive, and coprime to the period-120 modulus. -/
def ResidualSet (n k : ℕ) : Prop :=
  ∃ R : Finset ℕ, k ≤ R.card ∧ ∀ r ∈ R,
    3 ≤ r ∧ Odd r ∧ r.Coprime ((Nat.fib 120).gcd (Nat.fib 121-1)) ∧
    ∃ s t : ℕ, 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      r + Nat.fib s + Nat.fib t^2 = n

theorem residual_set_of_shifts {n k : ℕ} (cert : HasCoprimeShifts n k) : ResidualSet n k := by
  obtain ⟨X,hX,hcard,known⟩ := cert
  refine ⟨X.toFinset.image (fun x => n-x),?_,?_⟩
  · have inj : Set.InjOn (fun x : ℕ => n-x) (↑X.toFinset : Set ℕ) := by
      intro x hx y hy eq
      have hx' := (known x (List.mem_toFinset.mp hx)).1
      have hy' := (known y (List.mem_toFinset.mp hy)).1
      change n-x = n-y at eq
      omega
    simpa only [Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup hX] using hcard
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h3,ho,hcop,s,t,hs,ht,hfst,hshift⟩ := known x (List.mem_toFinset.mp hx)
    have hle : x ≤ n := by omega
    refine ⟨h3,Nat.odd_iff.mpr ho,?_,s,t,hs,ht,?_,?_⟩
    · simpa only [modulus,fibPair_eq_standard] using hcop
    · simp only [fibPair_eq_standard] at hfst
      exact hfst.imp Nat.odd_iff.mpr Nat.odd_iff.mpr
    · simp only [fibPair_eq_standard] at hshift
      rw [Nat.pow_two]
      omega

theorem residual_set_even {n : ℕ} (hn : 1392 ≤ n) (he : n%2 = 0) : ResidualSet n 10 :=
  residual_set_of_shifts (even_residuals hn he)

theorem residual_set_odd {n : ℕ} (hn : 1625 ≤ n) (ho : n%2 = 1) : ResidualSet n 9 :=
  residual_set_of_shifts (odd_residuals hn ho)

end A154258.Period120

#print axioms A154258.Period120.standard_modulus
#print axioms A154258.Period120.residual_set_even
#print axioms A154258.Period120.residual_set_odd
