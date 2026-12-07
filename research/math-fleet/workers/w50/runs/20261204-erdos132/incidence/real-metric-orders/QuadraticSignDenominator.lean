import Mathlib

/-! A direct common-denominator criterion for the ramified sign map of an
imaginary quadratic plane. The Gaussian case uses reduction modulo four. -/
namespace Erdos132.QuadraticSignDenominator

/-- At a prime dividing d exactly once, no primitive norm-one rotation
(a+b√(-d))/c has a denominator divisible by that prime. -/
theorem ramified (p d a b c : ℤ) (prime : Prime p) (pd : p∣d) (exactly : ¬p^2∣d)
    (norm : a^2+d*b^2=c^2) (primitive : ¬(p∣a ∧ p∣b ∧ p∣c)) : ¬p∣c := by
  intro hc
  obtain ⟨t,dt⟩ := pd
  obtain ⟨v,cv⟩ := hc
  have ha : p∣a := prime.dvd_of_dvd_pow (n:=2) ⟨p*v^2-t*b^2,by
    rw [dt,cv] at norm
    linear_combination norm⟩
  obtain ⟨u,au⟩ := ha
  have pt : ¬p∣t := by
    rintro ⟨j,hj⟩
    exact exactly ⟨j,by rw [dt,hj]; ring⟩
  have middle : t*b^2=p*(v^2-u^2) := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [dt,au,cv] at norm
    linear_combination norm
  have hb : p∣b := prime.dvd_of_dvd_pow ((prime.dvd_or_dvd ⟨_,middle⟩).resolve_left pt)
  exact primitive ⟨⟨u,au⟩,hb,⟨v,cv⟩⟩

private theorem mod_four : ∀x y : ZMod 4,x^2+y^2=0→
    (x=0 ∨ x=2) ∧ (y=0 ∨ y=2) := by decide

private theorem even_of_mod_four (a : ℤ) (h : (a:ZMod 4)=0 ∨ (a:ZMod 4)=2) : (2:ℤ)∣a := by
  rcases h with z|t
  · obtain ⟨k,eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp z
    exact ⟨2*k,by omega⟩
  · have q : ((a-2:ℤ):ZMod 4)=0 := by push_cast; rw [t,sub_self]
    obtain ⟨k,eq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-2) 4).mp q
    exact ⟨2*k+1,by omega⟩

/-- Every primitive Gaussian rational point of norm one has odd
denominator, so the residue of i can consistently be sent to 1 mod 2. -/
theorem gaussian (a b c : ℤ) (norm : a^2+b^2=c^2)
    (primitive : ¬((2:ℤ)∣a ∧ (2:ℤ)∣b ∧ (2:ℤ)∣c)) : ¬(2:ℤ)∣c := by
  intro hc
  obtain ⟨k,eq⟩ := hc
  have zero : ((c:ℤ):ZMod 4)^2=0 := by
    have h : ((2:ℤ):ZMod 4)^2=0 := by decide
    rw [eq,Int.cast_mul,mul_pow,h,zero_mul]
  have castnorm := congrArg (Int.castRingHom (ZMod 4)) norm
  change ((a^2+b^2:ℤ):ZMod 4)=((c^2:ℤ):ZMod 4) at castnorm
  push_cast at castnorm
  obtain ⟨x,y⟩ := mod_four _ _ (castnorm.trans zero)
  exact primitive ⟨even_of_mod_four a x,even_of_mod_four b y,⟨k,eq⟩⟩

end Erdos132.QuadraticSignDenominator
#print axioms Erdos132.QuadraticSignDenominator.ramified
#print axioms Erdos132.QuadraticSignDenominator.gaussian
