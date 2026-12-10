import DensityStages
import DensityGrowth
import DensityAdmissible

namespace BinaryCofactorDensity

private theorem coprime_prod_left {x : Nat} (ps : List Nat)
    (h : ∀ p ∈ ps, p.Coprime x) : ps.prod.Coprime x := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact (h p List.mem_cons_self).mul_left (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem coprime_sieveMod {x : Nat} (h : allowedDivisors x) (j : Nat) :
    (sieveMod j).Coprime x := by
  induction j with
  | zero => simp [sieveMod]
  | succ j ih =>
    apply ih.mul_left
    apply coprime_prod_left
    intro p hp
    have info := mem_newPrimes.mp hp
    exact forbidden_coprime h info.2.1 info.2.2.1

/-- An executable test for the positive integers all of whose divisors
are congruent to 1 or 3 modulo 8. -/
def divisorMark (n : Nat) : Bool := decide (0<n ∧
  ∀ d : Fin (n+1), d.val ∣ n → d.val%8 = 1 ∨ d.val%8 = 3)

theorem divisorMark_iff (n : Nat) : divisorMark n = true ↔ allowedDivisors n := by
  unfold divisorMark
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hn,h⟩ d hd
    exact h ⟨d, by have := Nat.le_of_dvd hn hd; omega⟩ hd
  · intro h
    have hn : 0<n := by
      cases n with
      | zero => have := h 5 (Nat.dvd_zero _); omega
      | succ n => omega
    exact ⟨hn, fun d hd => h d.val hd⟩

/-- The finite quantitative bound for every marked subfamily and every sieve stage. -/
theorem admissible_count_bound (marked : Nat → Bool)
    (allowed : ∀ n, marked n = true → allowedDivisors n) (j X : Nat) :
    (j+4)*((List.range X).filter marked).length ≤
      X + (j+4)*(2*coprimeCount (sieveMod j)) := by
  apply count_bound (M := sieveMod j)
  · exact reciprocal_growth (fun t => coprimeCount (sieveMod t)) sieveMod
      (fun t => coprimeCount_pos (sieveMod_pos t))
      (by rw [sieveMod_zero, coprimeCount_one]; exact Nat.le_refl 1)
      sieveMod_step j
  · exact admissible_period_bound marked (sieveMod j) X (sieveMod_odd j)
      allowed (fun x hx => coprime_sieveMod (allowed x hx) j)

/-- Integer formulation of natural density zero, with no hypothesis on the sieve
or the primes. A family need only satisfy the divisor condition. -/
theorem admissible_density_zero (marked : Nat → Bool)
    (allowed : ∀ n, marked n = true → allowedDivisors n) :
    ∀ k : Nat, ∃ T : Nat, ∀ X ≥ T, k*((List.range X).filter marked).length ≤ X := by
  apply zero_density_of_bounds _ (fun j => 2*coprimeCount (sieveMod j))
  exact admissible_count_bound marked allowed

/-- The full set of integers whose divisors are all 1 or 3 modulo 8 has natural density zero. -/
theorem divisor_class_density_zero :
    ∀ k : Nat, ∃ T : Nat, ∀ X ≥ T, k*((List.range X).filter divisorMark).length ≤ X :=
  admissible_density_zero divisorMark (fun n => (divisorMark_iff n).mp)

#print axioms admissible_count_bound
#print axioms divisor_class_density_zero

end BinaryCofactorDensity
