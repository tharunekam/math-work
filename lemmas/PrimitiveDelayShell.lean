import lemmas.PrimitiveDepthAssembly

namespace PrimitiveSelector

theorem selector_budget_after_three {k : Nat} (hk : 3 ≤ k) :
    100*(k+1) ≤ selectorPeriod k := by
  obtain ⟨j,hj⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
  subst k
  have eq : selectorPeriod (j+3)=6250*25^j := by
    unfold selectorPeriod
    rw [show 2*(j+3)-1=5+2*j by omega,Nat.pow_add,Nat.pow_mul]
    change 2*(3125*25^j)=6250*25^j
    omega
  rw [eq]
  exact large_depth_budget j

private theorem self_le_pow_three (n : Nat) : n ≤ 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < 3^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- Each fixed finite family of obstruction primes has enough room in
every sufficiently high selector shell. -/
theorem delay_spacing {C k : Nat} (hk : 3 ≤ k) (hC : C ≤ k) :
    8*5^(2*k+1)*C < 3^(selectorPeriod k) := by
  let m := 2*k+1
  have budget := selector_budget_after_three hk
  have power : 5^m ≤ 3^(2*m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have upper : 8*5^m*C ≤ 3^(2+2*m+C) := by
    rw [Nat.pow_add 3 (2+2*m) C, Nat.pow_add 3 2 (2*m)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) power) (self_le_pow_three C)
  have strict : 2+2*m+C < selectorPeriod k := by dsimp [m]; omega
  exact Nat.lt_of_le_of_lt upper (Nat.pow_lt_pow_right (by decide) strict)

/-- The offset 25^D and the selected free coordinates all fit in the
size interval that defines maximal depth k. -/
theorem delay_shell {k D M x y : Nat} (hk : 3 ≤ k) (hD : D<k)
    (hM : M < 3^(selectorPeriod k)) (hx : 3^(selectorPeriod k) ≤ x)
    (hxx : x < 3^(selectorPeriod k)+M) (hy : y < M) :
    9^(selectorPeriod k) ≤ 1+25^D+x^2+y^2 ∧
      1+25^D+x^2+y^2 < 9^(25*selectorPeriod k) := by
  let E := selectorPeriod k
  have budget : 100*(k+1) ≤ E := selector_budget_after_three hk
  have ident : (3^E)^2 = 9^E := by rw [← Nat.pow_mul,Nat.mul_comm E 2,Nat.pow_mul]
  have off : 25^D ≤ 9^E := by
    calc
      25^D ≤ (9^2)^D := Nat.pow_le_pow_left (by decide) D
      _ = 9^(2*D) := (Nat.pow_mul 9 2 D).symm
      _ ≤ 9^E := Nat.pow_le_pow_right (by decide) (by omega)
  have lower := Nat.pow_le_pow_left hx 2
  have xbound := Nat.pow_le_pow_left (show x ≤ 2*(3^E) by dsimp [E]; omega) 2
  have ybound := Nat.pow_le_pow_left (show y ≤ 3^E by dsimp [E]; omega) 2
  change (3^E)^2 ≤ x^2 at lower
  rw [Nat.mul_pow,ident] at xbound
  rw [ident] at lower ybound
  have pos : 0 < 9^E := Nat.pow_pos (by decide)
  have positiveOffset : 0 < 25^D := Nat.pow_pos (by decide)
  have top : 9^(E+1) ≤ 9^(25*E) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at top
  change 9^E ≤ 1+25^D+x^2+y^2 ∧ 1+25^D+x^2+y^2 < 9^(25*E)
  constructor <;> omega

#print axioms delay_spacing
#print axioms delay_shell
end PrimitiveSelector
