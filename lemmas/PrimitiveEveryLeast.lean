import lemmas.PrimitiveDelayCoordinates
import lemmas.PrimitiveDelayShell

namespace PrimitiveSelector

/-- The first root 1 works, and the minimum possible second exponent on that
branch is exactly D, allowing arbitrary powers of two and free coordinates. -/
def LeastSecondAt (k D n x y : Nat) : Prop :=
  n%8=7 ∧ 9^(selectorPeriod k) ≤ n ∧ n < 9^(25*selectorPeriod k) ∧
  (n-1)%5^(2*k+1)=25^k ∧ n = 1+(2^0*5^D)^2+x^2+y^2 ∧
  ∀ c d u v : Nat, n=1+(2^c*5^d)^2+u^2+v^2 → D ≤ d

private theorem square_power (p e : Nat) : (p^e)^2=(p^2)^e := by
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm e 2]

/-- Every prescribed least exponent occurs at every sufficiently large
maximal selector depth. This includes zero. -/
theorem every_least_second_exponent (D : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ∃ n x y : Nat, LeastSecondAt k D n x y := by
  refine ⟨delayConstant D+D+3,?_⟩
  intro k lower
  have hk : D<k := by omega
  have k3 : 3 ≤ k := by omega
  have space : delayModulus D k < 3^(selectorPeriod k) :=
    delay_spacing k3 (by omega : delayConstant D ≤ k)
  obtain ⟨x,y,hx,hxx,hy,h8,h5,excl⟩ :=
    delay_finite_coordinates D k (3^(selectorPeriod k)) hk
  obtain ⟨lo,hi⟩ := delay_shell k3 hk space hx hxx hy
  have modEight : (1+25^D+x^2+y^2)%8=7 := by
    rw [Nat.add_assoc 1 (25^D) (x^2), Nat.add_assoc 1 (25^D+x^2) (y^2), Nat.add_mod, h8]
  refine ⟨1+25^D+x^2+y^2,x,y,modEight,lo,hi,?_,?_,?_⟩
  · have sub : 1+25^D+x^2+y^2-1=25^D+x^2+y^2 := by
      rw [Nat.add_assoc 1 (25^D) (x^2), Nat.add_assoc 1 (25^D+x^2) (y^2),
        Nat.add_sub_cancel_left]
    rw [sub,h5]
  · simp only [Nat.pow_zero,Nat.one_mul,square_power]
  · intro c d u v hr
    apply Decidable.byContradiction
    intro missing
    simp only [Nat.mul_pow,square_power] at hr
    change 1+25^D+x^2+y^2=1+4^c*25^d+u^2+v^2 at hr
    exact excl c d u v (by omega) (by omega)

/-- No fixed upper bound on the successful first-root-one branch can cover
all the represented primitive inputs congruent to seven modulo eight. -/
theorem no_uniform_second_exponent (B : Nat) :
    ∃ n : Nat, n%8=7 ∧ (∃ d x y : Nat, n=1+(2^0*5^d)^2+x^2+y^2) ∧
      ∀ c d u v : Nat, n=1+(2^c*5^d)^2+u^2+v^2 → B<d := by
  obtain ⟨K,all⟩ := every_least_second_exponent (B+1)
  obtain ⟨n,x,y,h⟩ := all K (Nat.le_refl _)
  exact ⟨n,h.1,⟨B+1,x,y,h.2.2.2.2.1⟩,fun c d u v rep => h.2.2.2.2.2 c d u v rep⟩

#print axioms every_least_second_exponent
#print axioms no_uniform_second_exponent

end PrimitiveSelector
