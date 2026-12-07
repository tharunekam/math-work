import Mathlib

/-! Residue-group audit for the characteristic-seven criterion. The actual
F7 image hypothesis at an inert quadratic degree-one prime is precisely
the sign condition; norm-one alone does not give it. -/
namespace Erdos132.QuadraticSevenLocal
variable {k : Type*} [Field k]

private theorem prime_units : ∀a : ZMod 7,a≠0→a^6=1 := by decide

theorem sign_of_six_eight {x : k} (six : x^6=1) (eight : x^8=1) : x=1 ∨ x= -1 := by
  have square : x^2=1 := by
    calc
      x^2 = x^6*x^2 := by rw [six,one_mul]
      _ = x^8 := by ring
      _ = 1 := eight
  have factors : (x-1)*(x+1)=0 := by linear_combination square
  rcases mul_eq_zero.mp factors with pos|neg
  · exact .inl (sub_eq_zero.mp pos)
  · right; linear_combination neg

/-- At an inert degree-one prime the residue conjugation is Frobenius.
The norm identity is x⁷x=1. Since 6 and 8 have gcd 2, its prime-field
residues are exactly ±1. -/
theorem prime_field_iff_sign (f : ZMod 7 →+* k) (x : k) (unit : x^7*x=1) :
    x∈Set.range f ↔ x=1 ∨ x= -1 := by
  have eight : x^8=1 := by simpa only [pow_succ] using unit
  constructor
  · rintro ⟨a,rfl⟩
    have nz : a≠0 := by intro zero; simp [zero] at unit
    have six := congrArg f (prime_units a nz)
    apply sign_of_six_eight _ eight
    simpa only [map_pow,map_one] using six
  · rintro (rfl|rfl)
    · exact ⟨1,map_one f⟩
    · exact ⟨-1,by simp⟩

/-- In every extension containing j²=−1 the exact physical Gaussian
phase (3+4i)/5 specializes to x=2−2j, of order exactly eight and outside
the prime field. The identities witness that the F7 theorem cannot be
applied from inert degree one without a separate phase restriction. -/
theorem gaussian_eight (f : ZMod 7 →+* k) (j : k) (root : j^2= -1) :
    let x := 2-2*j
    5*x=3+4*j ∧ x^2= -j ∧ x^4= -1 ∧ x^8=1 ∧ x∉Set.range f := by
  let x : k := 2-2*j
  have seven : (7:k)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg f (show (7:ZMod 7)=0 by decide)
  have sign : (-1:k)≠1 := by
    simpa only [map_neg,map_one] using f.injective.ne (by decide : (-1:ZMod 7)≠1)
  have rational : 5*x=3+4*j := by dsimp [x]; linear_combination (1-2*j)*seven
  have square : x^2= -j := by dsimp [x]; linear_combination 4*root-j*seven
  have fourth : x^4= -1 := by
    calc
      _ = (x^2)^2 := by ring
      _ = _ := by rw [square]; simpa only [neg_sq] using root
  have eighth : x^8=1 := by
    calc
      _ = (x^4)^2 := by ring
      _ = _ := by rw [fourth]; ring
  have outside : x∉Set.range f := by
    intro inside
    have norm : x^7*x=1 := by simpa only [pow_succ] using eighth
    rcases (prime_field_iff_sign f x norm).mp inside with pos|neg
    · exact sign (fourth.symm.trans (by rw [pos,one_pow]))
    · exact sign (fourth.symm.trans (by rw [neg]; ring))
  exact ⟨rational,square,fourth,eighth,outside⟩

end Erdos132.QuadraticSevenLocal
#print axioms Erdos132.QuadraticSevenLocal.prime_field_iff_sign
#print axioms Erdos132.QuadraticSevenLocal.gaussian_eight
