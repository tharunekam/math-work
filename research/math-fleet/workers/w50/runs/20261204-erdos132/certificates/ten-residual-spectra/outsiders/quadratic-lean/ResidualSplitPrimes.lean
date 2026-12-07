import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

namespace Erdos132.ResidualPrimes

theorem no_squares_of_euler {p h : ℕ} [Fact p.Prime] (ν : ZMod p)
    (half : 2*h=p-1) (nz : ν≠0) (test : ν^h≠1) : ∀ x:ZMod p,x^2≠ν := by
  intro x eq
  have nonzero : x≠0 := by
    rintro rfl
    exact nz (by simpa using eq.symm)
  apply test
  rw [←eq,←pow_mul,half]
  exact ZMod.pow_card_sub_one_eq_one nonzero

instance prime40039 : Fact (Nat.Prime 40039) := ⟨by norm_num⟩
theorem nonsquare40039 (x : ZMod 40039) : x^2≠3 :=
  no_squares_of_euler (h:=20019) 3 (by decide) (by decide) (by decide +kernel) x
#print axioms nonsquare40039

instance prime40009 : Fact (Nat.Prime 40009) := ⟨by norm_num⟩
theorem nonsquare40009 (x : ZMod 40009) : x^2≠11 :=
  no_squares_of_euler (h:=20004) 11 (by decide) (by decide) (by decide +kernel) x
#print axioms nonsquare40009

instance prime40111 : Fact (Nat.Prime 40111) := ⟨by norm_num⟩
theorem nonsquare40111 (x : ZMod 40111) : x^2≠3 :=
  no_squares_of_euler (h:=20055) 3 (by decide) (by decide) (by decide +kernel) x
#print axioms nonsquare40111

instance prime40013 : Fact (Nat.Prime 40013) := ⟨by norm_num⟩
theorem nonsquare40013 (x : ZMod 40013) : x^2≠2 :=
  no_squares_of_euler (h:=20006) 2 (by decide) (by decide) (by decide +kernel) x
#print axioms nonsquare40013

end Erdos132.ResidualPrimes
