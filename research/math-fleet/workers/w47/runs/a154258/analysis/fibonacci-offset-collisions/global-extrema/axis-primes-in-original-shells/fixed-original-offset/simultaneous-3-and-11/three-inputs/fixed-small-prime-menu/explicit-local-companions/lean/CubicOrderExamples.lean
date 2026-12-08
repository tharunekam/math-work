import CubicOrder

namespace A154258.Pocklington

private theorem factor_of_four {q : ℕ} (hq : q.Prime) (hd : q∣4) : q=2 :=
  prime_divisor_two_power (a:=2) hq hd

/-- Negative discriminant, beyond the quadratic order bound. -/
example : Nat.Prime 17 := by
  apply prime_of_cubic_order (F:=4) (j:=0) (by decide) (by decide)
    (by decide) (by decide) (4 : ZMod 17) (by decide)
  intro q hq hd
  obtain rfl := factor_of_four hq hd
  exact ⟨8,by decide⟩

/-- The discriminant equals five, strictly between four and nine. -/
example : Nat.Prime 29 := by
  apply prime_of_cubic_order (F:=4) (j:=2) (by decide) (by decide)
    (by decide) (by decide) (12 : ZMod 29) (by decide)
  intro q hq hd
  obtain rfl := factor_of_four hq hd
  exact ⟨14,by decide⟩

/-- A genuine semiprime has a square discriminant and fails the check. -/
example : ¬ CubicDiscriminantCheck 91 6 1 := by decide

end A154258.Pocklington
