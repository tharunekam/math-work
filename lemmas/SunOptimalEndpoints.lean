import lemmas.PrimitiveFinite

/-! Actual successful and failed pairs in the extremal progression. -/
namespace SunOptimalEndpoints
set_option exponentiation.threshold 495
set_option maxRecDepth 4096

def offset (b d : Nat) : Nat := 9^b + 4*25^d

private theorem shift {m : Nat} (e k : Nat) (hm : 1 < m) (period : 25^495 % m = 1) :
    25^(e+495*k)%m = 25^e%m := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (25^495), period,
    Nat.one_pow, Nat.mod_eq_of_lt hm, Nat.mul_one, Nat.mod_mod]

private theorem periodic {m : Nat} (b d t k : Nat) (hm : 1<m) (hp : 25^495%m=1) :
    (offset b (d+495*k)+t)%m = (offset b d+t)%m := by
  simp only [offset, Nat.add_mod, Nat.mul_mod, shift d k hm hp, Nat.mod_mod]

/-- Every member admits the stated fixed pair and the same two free coordinates. -/
theorem successful_family (k : Nat) :
    let n := offset 39 (13+495*k)+8698
    n%8=7 ∧ n%3129357=1783397 ∧
      n=(3^39)^2+(2*5^(13+495*k))^2+7^2+93^2 := by
  dsimp
  refine ⟨(periodic 39 13 8698 k (by decide) (by decide)).trans (by decide),
    (periodic 39 13 8698 k (by decide) (by decide)).trans (by decide), ?_⟩
  rw [Nat.mul_pow, Nat.pow_right_comm 5 (13+495*k) 2]
  change (9^39+4*25^(13+495*k))+8698 = (3^39)^2+4*25^(13+495*k)+7^2+93^2
  have eq9 : (3^39)^2 = 9^39 := by decide
  rw [eq9]

/-- At gap 14818 the displayed pair fails on an infinite family in the same class. -/
theorem failed_family (k : Nat) :
    let S := offset 80 (108+495*k)
    let n := S+14818
    n%8=7 ∧ n%3129357=1783397 ∧ ∀ x y : Nat, n ≠ S+x^2+y^2 := by
  dsimp
  refine ⟨(periodic 80 108 14818 k (by decide) (by decide)).trans (by decide),
    (periodic 80 108 14818 k (by decide) (by decide)).trans (by decide), ?_⟩
  intro x y h
  have bad := SunPrimitiveFinite.excludesNorm (p:=31) (mask:=303908791) (m:=14818)
    (by decide) (by decide) (by decide) x y
  apply bad
  omega

end SunOptimalEndpoints
#print axioms SunOptimalEndpoints.successful_family
#print axioms SunOptimalEndpoints.failed_family
