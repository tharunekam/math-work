import RamifiedLeading

namespace Erdos132.RamifiedLeading

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

private theorem order_le (rho : R →+* F) {pi q : R} (nonzero : pi ≠ 0) (vanish : rho pi = 0)
    {j k : Nat} {a b : F} (active : b ≠ 0) (left : Leading rho pi q j a)
    (right : Leading rho pi q k b) : j ≤ k := by
  obtain ⟨u,hu,_⟩ := left
  obtain ⟨v,hv,rv⟩ := right
  by_contra! h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j from h)
  have eq : pi^k*(pi*(pi^m*u)) = pi^j*u := by
    rw [hm,pow_add,pow_succ]
    ring
  have normalized := mul_left_cancel₀ (pow_ne_zero k nonzero) (eq.trans (hu.symm.trans hv))
  have red := congrArg rho normalized
  rw [map_mul,vanish,zero_mul] at red
  exact active (rv.symm.trans red.symm)

/-- Both the exponent and unit residue of a nonzero leading term are
determined by the norm even if the uniformizer is different from two. -/
theorem unique (rho : R →+* F) {pi q : R} (nonzero : pi ≠ 0) (vanish : rho pi = 0)
    {j k : Nat} {a b : F} (na : a ≠ 0) (nb : b ≠ 0)
    (left : Leading rho pi q j a) (right : Leading rho pi q k b) : j = k ∧ a=b := by
  have levels := Nat.le_antisymm (order_le rho nonzero vanish nb left right)
    (order_le rho nonzero vanish na right left)
  subst k
  obtain ⟨u, hu, ru⟩ := left
  obtain ⟨v, hv, rv⟩ := right
  have uv := mul_left_cancel₀ (pow_ne_zero j nonzero) (hu.symm.trans hv)
  exact ⟨rfl,ru.symm.trans ((congrArg rho uv).trans rv)⟩

/-- In residue characteristic two the nonzero scalar at any one level
can be cancelled, after which squaring uniquely determines the digit. -/
theorem unique_digit [CharP F 2] (rho : R →+* F) {pi q : R} (nonzero : pi ≠ 0)
    (vanish : rho pi=0) (weight : Nat → F) (unit : ∀ i, weight i ≠ 0)
    {j k : Nat} {a b : F} (na : a ≠ 0) (nb : b ≠ 0)
    (left : Leading rho pi q j (weight j * a^2))
    (right : Leading rho pi q k (weight k * b^2)) : j=k ∧ a=b := by
  obtain ⟨level,coef⟩ := unique rho nonzero vanish (mul_ne_zero (unit j) (pow_ne_zero _ na))
    (mul_ne_zero (unit k) (pow_ne_zero _ nb)) left right
  subst k
  have squares := mul_left_cancel₀ (unit j) coef
  have ht : (2:F)=0 := CharP.cast_eq_zero F 2
  have zero : (a-b)^2=0 := by
    rw [sub_sq,ht,zero_mul,zero_mul,sub_zero,squares]
    calc b^2+b^2 = 2*b^2 := (two_mul _).symm
         _ = 0 := by rw [ht,zero_mul]
  exact ⟨rfl,sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero)⟩

end Erdos132.RamifiedLeading

#print axioms Erdos132.RamifiedLeading.unique
#print axioms Erdos132.RamifiedLeading.unique_digit
