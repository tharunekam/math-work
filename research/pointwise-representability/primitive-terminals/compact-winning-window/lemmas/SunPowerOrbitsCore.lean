module
prelude
public import Init.Data.Bool
public import Init.Data.List.Nat
public import Init.Data.Nat.Mod
public import Init.RCases

@[expose] public section

namespace SunPowerOrbits

/-- The residue list contains the initial power and is closed under one multiplication. -/
def orbit (m base : Nat) (xs : List Nat) : Bool :=
  decide (1%m ∈ xs) && xs.all fun x => decide ((x*base)%m ∈ xs)

/-- Every nonnegative power has a residue in a checked closed list. -/
theorem covers {m base : Nat} {xs : List Nat} (checked : orbit m base xs = true)
    (e : Nat) : base^e % m ∈ xs := by
  obtain ⟨start, step⟩ := Bool.and_eq_true_iff.mp checked
  induction e with
  | zero => exact of_decide_eq_true start
  | succ e ih =>
    have h := of_decide_eq_true (List.all_eq_true.mp step _ ih)
    simpa only [Nat.pow_succ, Nat.mul_mod, Nat.mod_mod] using h

/-- An excluded pair of power orbits contradicts a prescribed input residue. -/
theorem rejects {m A B K n b d r t z : Nat} {xs ys : List Nat}
    (split : n=A*9^b+B*25^d+K*r) (nm : n%m=t) (rm : r%m=z)
    (hx : orbit m 9 xs = true) (hy : orbit m 25 ys = true)
    (cert : xs.all (fun x => ys.all (fun y => decide ((A*x+B*y+K*z)%m ≠ t))) = true) : False := by
  have h := List.all_eq_true.mp cert _ (covers hx b)
  apply of_decide_eq_true (List.all_eq_true.mp h _ (covers hy d))
  calc
    _ = (A*(9^b%m)+B*(25^d%m)+K*(r%m))%m := by rw [rm]
    _ = (A*9^b+B*25^d+K*r)%m := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = t := split ▸ nm

end SunPowerOrbits
