import Init

namespace BinaryCofactor53

/-- The binary unitary component contains 25 at exactly the residue needed
to contradict simplicity of the ordinary prime 5. -/
theorem twenty_seed {a : Nat} (h : a % 20 = 10) : 25 ∣ 2^a + 1 := by
  have periodic (j : Nat) : 2^(20*j+10) % 25 = 24 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 20*(j+1)+10 = (20*j+10)+20 by omega, Nat.pow_add,
        Nat.mul_mod, ih] <;> decide
  have res : 2^a % 25 = 24 := by
    have eqn : a = 20*(a/20)+10 := by omega
    exact (congrArg (fun t : Nat => 2^t % 25) eqn).trans (periodic (a/20))
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, res] <;> decide

#print axioms twenty_seed

end BinaryCofactor53
