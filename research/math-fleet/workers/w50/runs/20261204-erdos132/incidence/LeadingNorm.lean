import ResidueMatching

namespace Erdos132.LeadingNorm

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2]

/-- A leading residue of a norm records both the filtration index and
the square of its first nonzero digit difference. -/
def HasLeading (rho : R →+* F) (q : R) (k : Nat) (d : F) : Prop :=
  ∃ u : R, q = (2 : R)^k * u ∧ rho u = d^2

private theorem level_le (rho : R →+* F) (two_ne : (2 : R) ≠ 0)
    {q : R} {k l : Nat} {d e : F} (ne : e ≠ 0)
    (hk : HasLeading rho q k d) (hl : HasLeading rho q l e) : k ≤ l := by
  obtain ⟨u, hu, _⟩ := hk
  obtain ⟨v, hv, rv⟩ := hl
  by_contra! h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show l+1 ≤ k from by omega)
  have powers : (2 : R)^l * (2 * ((2 : R)^m * u)) = (2 : R)^k * u := by
    rw [hm, pow_add, pow_succ]
    ring
  have eq : 2 * ((2 : R)^m * u) = v :=
    mul_left_cancel₀ (pow_ne_zero l two_ne) (powers.trans (hu.symm.trans hv))
  have rz := congrArg rho eq
  have two_zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [map_mul, map_ofNat, two_zero, zero_mul] at rz
  exact (pow_ne_zero 2 ne) (rv.symm.trans rz.symm)

/-- Equal norms force equal levels and equal leading differences. Squaring
is injective in every characteristic-two residue field. -/
theorem unique (rho : R →+* F) (two_ne : (2 : R) ≠ 0) {q : R} {k l : Nat}
    {d e : F} (nd : d ≠ 0) (ne : e ≠ 0)
    (hk : HasLeading rho q k d) (hl : HasLeading rho q l e) : k = l ∧ d = e := by
  have levels := Nat.le_antisymm (level_le rho two_ne ne hk hl) (level_le rho two_ne nd hl hk)
  subst l
  obtain ⟨u, hu, ru⟩ := hk
  obtain ⟨v, hv, rv⟩ := hl
  have uv := mul_left_cancel₀ (pow_ne_zero k two_ne) (hu.symm.trans hv)
  have squares : d^2 = e^2 := ru.symm.trans ((congrArg rho uv).trans rv)
  have ht : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hz : (d-e)^2 = 0 := by
    rw [sub_sq, ht, zero_mul, zero_mul, sub_zero, squares]
    calc e^2 + e^2 = 2 * e^2 := (two_mul _).symm
         _ = 0 := by rw [ht, zero_mul]
  exact ⟨rfl, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)⟩

omit [IsDomain R] in
/-- When both differences are divisible by 2^k, the norm at level 2k
has leading coefficient the square of their residual sum. -/
theorem even (rho : R →+* F) (k : Nat) (a b : R) :
    HasLeading rho (((2:R)^k * a)^2 + ((2:R)^k * b)^2) (k+k) (rho (a+b)) := by
  refine ⟨a^2+b^2, ?_, ?_⟩
  · rw [pow_add]
    ring
  · have ht : (2 : F) = 0 := CharP.cast_eq_zero F 2
    simp only [map_add, map_pow, add_sq, ht, zero_mul, add_zero]

omit [IsDomain R] in
/-- With a+b=2c, the next level has leading coefficient the square of
the second coordinate. No square root or choice of a residue lift enters
this identity. -/
theorem odd (rho : R →+* F) (k : Nat) (a b c : R) (div : a+b = 2*c) :
    HasLeading rho (((2:R)^k * a)^2 + ((2:R)^k * b)^2) (k+k+1) (rho b) := by
  refine ⟨2*c^2 - 2*c*b + b^2, ?_, ?_⟩
  · have ha : a = 2*c-b := eq_sub_of_add_eq div
    rw [ha, pow_succ, pow_add]
    ring
  · have ht : (2 : F) = 0 := CharP.cast_eq_zero F 2
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ht, zero_mul, sub_zero, zero_add]

end Erdos132.LeadingNorm

#print axioms Erdos132.LeadingNorm.unique
#print axioms Erdos132.LeadingNorm.even
#print axioms Erdos132.LeadingNorm.odd
