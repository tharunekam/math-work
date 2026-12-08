module
prelude
public import FifteenMatching
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section
namespace A154258.PrimeMatching

theorem factorProperty_natPrime {n : Nat} (h : PrimeFactorProperty n) : Nat.Prime n := by
  refine Nat.prime_def.mpr ⟨h.1, ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := ha
  rcases h.2 a b hb with x | y
  · exact Or.inl x
  · exact Or.inr (by simpa only [y, Nat.mul_one] using hb.symm)

theorem matching_pair_is_fib (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((fibPair n).2, (fibPair n).1+(fibPair n).2) = (Nat.fib (n+1), Nat.fib (n+2))
    rw [ih, Nat.fib_add_two]

theorem matching_F_is_fib (n : Nat) : F n = Nat.fib n :=
  congrArg Prod.fst (matching_pair_is_fib n)

theorem fifteen_distinct_prime_Fibonacci_representations_976102 :
    fifteen.length=15 ∧ fifteen.Pairwise Disjoint ∧
    ∀ w ∈ fifteen, Nat.Prime w.prime ∧ 2<w.prime ∧ w.prime%2=1 ∧
      1<w.ordinary ∧ 1<w.squared ∧ (Nat.fib w.ordinary%2=1 ∨ Nat.fib w.squared%2=1) ∧
      w.prime+Nat.fib w.ordinary+Nat.fib w.squared^2=976102 := by
  obtain ⟨len, distinct, all⟩ := fifteen_matching_976102
  refine ⟨len, distinct, ?_⟩
  intro w hw
  obtain ⟨hp, ha⟩ := all w hw
  exact ⟨factorProperty_natPrime hp, by simpa only [Arithmetic, matching_F_is_fib, pow_two] using ha⟩

#print axioms fifteen_distinct_prime_Fibonacci_representations_976102
end A154258.PrimeMatching
