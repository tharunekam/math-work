import ThreePrimeTorsion

namespace Erdos132.ThreePrimeLastOrder
variable {R C : Type*} [CommRing R] [Field C]

theorem sixth_quadratic {s : C} (h : IsPrimitiveRoot s 6) : s^2-s+1=0 := by
  have n3 := h.pow_ne_one_of_pos_of_lt (by decide : (3:ℕ)≠0) (by decide : 3<6)
  have n2 := h.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) (by decide : 2<6)
  have factor : (s^3-1)*(s^3+1)=0 := by linear_combination h.pow_eq_one
  have minus := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr n3)
  have no : s+1≠0 := by intro e; apply n2; linear_combination (s-1)*e
  have f : (s+1)*(s^2-s+1)=0 := by linear_combination minus
  exact (mul_eq_zero.mp f).resolve_left no

theorem short_nonunit (emb : R →+* C) (inj : Function.Injective emb)
    (two : ¬IsUnit (2:R)) (A : R) (six : IsPrimitiveRoot ((emb A)^4) 6) :
    ¬IsUnit (A-A^2-1) := by
  have q : A^8-A^4+1=0 := by
    apply inj
    have h := sixth_quadratic six
    simpa only [map_add,map_sub,map_pow,map_one,map_zero,←pow_mul] using h
  let H := -2*A+5*A^2-8*A^3+10*A^4-8*A^5+5*A^6-2*A^7
  have product : (A-A^2-1)^4=2*H := by dsimp [H]; linear_combination q
  intro unit
  have u := unit.pow 4
  rw [product] at u
  exact two (isUnit_mul.mp u).1

theorem integral_short_nonunit [Algebra.IsIntegral ℤ R] [FaithfulSMul ℤ R]
    (emb : R →+* C) (inj : Function.Injective emb) (A : R)
    (six : IsPrimitiveRoot ((emb A)^4) 6) : ¬IsUnit (A-A^2-1) := by
  have two : ¬IsUnit (2:R) := by
    intro h
    have bad : (2:ℕ)=1 := (isUnit_natCast_iff_eq_one (R:=R)).mp h
    contradiction
  exact short_nonunit emb inj two A six

theorem square_impossible {s A : C} (six : IsPrimitiveRoot s 6)
    (a : ℕ) (eight : IsPrimitiveRoot (A^(3^a)) 8) : A^4≠s^2 := by
  intro h
  have z : A^12=1 := by
    rw [show (12:ℕ)=4*3 by decide,pow_mul,h,←pow_mul]
    exact six.pow_eq_one
  have check : (A^(3^a))^12=1 := by rw [←pow_mul,Nat.mul_comm (3^a) 12,pow_mul,z,one_pow]
  have bad := eight.dvd_of_pow_eq_one 12 check
  norm_num at bad

end Erdos132.ThreePrimeLastOrder

#print axioms Erdos132.ThreePrimeLastOrder.short_nonunit
#print axioms Erdos132.ThreePrimeLastOrder.integral_short_nonunit
#print axioms Erdos132.ThreePrimeLastOrder.square_impossible
