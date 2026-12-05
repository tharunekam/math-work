import SplitFive

/-! Exact represented numbers requiring longer inspection in the 5-adic selector. -/

namespace SunPersistentSelector

private theorem square_pow (a j : Nat) : (a^2)^j = (a^j)^2 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 j]

/-- Every scaled copy of the first rescuing layer gives an exact Sun witness. -/
theorem represented_layer_four (k s : Nat) :
    A308734SplitFive.Represented (1+25^(k+4)*4^s*214) := by
  refine ⟨0,0,s+1,k,1815*(2^s*5^k),8961*(2^s*5^k),?_⟩
  have h25 : 25^k=(5^k)^2 := square_pow 5 k
  have h4 : 4^s=(2^s)^2 := square_pow 2 s
  rw [Nat.pow_add 25 k 4, h25, h4, Nat.pow_succ]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.one_pow]
  grind

/-- An independent infinite family of represented pure powers of four. -/
theorem four_equal_roots (s : Nat) : A308734SplitFive.Represented (4^(s+1)) := by
  refine ⟨s,0,s,0,2^s,2^s,?_⟩
  have h4 : 4^s=(2^s)^2 := square_pow 2 s
  rw [Nat.pow_succ, h4]
  simp only [Nat.pow_zero, Nat.mul_one]
  grind

#print axioms represented_layer_four
#print axioms four_equal_roots

end SunPersistentSelector
