import PrimeRulerDivisors

/-! A bounded divisibility test supplies the unbounded Euclidean prime witness. -/
namespace Ramsey552.PrimeCheck

def test (p : Nat) : Prop :=
  ∀ d : Fin (p+1), p % d.val=0 → d.val=1 ∨ d.val=p

instance (p : Nat) : Decidable (test p) := inferInstanceAs
  (Decidable (∀ d : Fin (p+1), p % d.val=0 → d.val=1 ∨ d.val=p))

theorem divisor {p : Nat} (pos : 0<p) (pass : test p) : PrimeRuler.PrimeDivisor p := by
  apply PrimeRuler.primeDivisor_of_divisors
  intro d hd
  have bound := Nat.le_of_dvd pos hd
  exact pass ⟨d,by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

example : PrimeRuler.PrimeDivisor 3 := divisor (by decide) (by decide)
example : PrimeRuler.PrimeDivisor 17 := divisor (by decide) (by decide)
example : ¬test 15 := by decide

#print axioms divisor
end Ramsey552.PrimeCheck
