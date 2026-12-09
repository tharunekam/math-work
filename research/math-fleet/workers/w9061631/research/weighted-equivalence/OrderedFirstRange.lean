import OrderedPrimeDenominators

/-! The first denominator in an ordered 5/p decomposition has 5x at most
2p+2. A repeated minimum explains both exceptional values above 2p. -/
namespace SierpinskiOrderedEgyptian

private theorem both_large {p x y z : ℕ} (hp : p.Prime) (hx : 0<x)
    (hy : 0<y) (hz : 0<z) (dy : p∣y) (dz : p∣z)
    (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) : 3*x≤p := by
  have py := Nat.le_of_dvd hy dy
  have pz := Nat.le_of_dvd hz dz
  by_contra! bad
  have pos := Nat.mul_pos hy hz
  nlinarith only [Nat.mul_lt_mul_of_pos_right bad pos,
    Nat.mul_le_mul_right (x*z) py,Nat.mul_le_mul_right (x*y) pz,eqn]

theorem first_range {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) :
    5*x≤2*p+2 ∧ (x<y → 5*x<2*p) := by
  by_cases dy : p∣y
  · have dz := largest_denominator hp p5 hx (by omega) (by omega) xy yz eqn
    have cap := both_large hp hx (by omega) (by omega) dy dz eqn
    omega
  · obtain ⟨t,k,u,ht,hk,hu,ez,ek,recn,cap,xu⟩ := ratio_parameters hp p5 hx xy yz dy eqn
    have trec : 5*t=p*u+1 := by
      have e := congrArg (fun v : ℕ => 5*v) xu
      change 5*(x*u)=5*(t+k) at e
      nlinarith only [e,recn]
    have kt : k≤t := by
      by_contra! bad
      nlinarith only [Nat.mul_lt_mul_of_pos_right bad hx,Nat.mul_le_mul_right k xy,ek]
    constructor
    · by_contra! bad
      have opposite := Nat.mul_lt_mul_of_pos_right bad hu
      nlinarith only [opposite,recn,trec,kt,hu]
    · intro strict
      have kt' : k<t := by
        by_contra! bad
        nlinarith only [Nat.mul_le_mul_right x bad,Nat.mul_lt_mul_of_pos_right strict hk,ek]
      by_contra! bad
      have opposite := Nat.mul_le_mul_right u bad
      nlinarith only [opposite,recn,trec,kt']

/-- Exactly the two repeated-minimum identities have first denominator above
2p/5. Their largest denominators are respectively px and px/2. -/
theorem repeated_minimum {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) :
    x=y ↔ (5*x=2*p+1 ∧ z=p*x) ∨ (5*x=2*p+2 ∧ 2*z=p*x) := by
  obtain ⟨cap,strict⟩ := first_range hp p5 hx xy yz eqn
  constructor
  · rintro rfl
    have short : (5*x)*z=2*p*z+p*x := by
      apply Nat.eq_of_mul_eq_mul_left hx
      calc x*((5*x)*z) = 5*x*x*z := by ring
           _ = p*(x*z+x*z+x*x) := eqn
           _ = x*(2*p*z+p*x) := by ring
    have low : 2*p<5*x := by
      by_contra! bad
      nlinarith only [Nat.mul_le_mul_right z bad,short,Nat.mul_pos hp.pos hx]
    have choices : 5*x=2*p+1 ∨ 5*x=2*p+2 := by omega
    rcases choices with one|two
    · refine Or.inl ⟨one,?_⟩
      rw [one,Nat.add_mul,Nat.one_mul] at short
      omega
    · refine Or.inr ⟨two,?_⟩
      rw [two,Nat.add_mul] at short
      omega
  · rintro (⟨a,_⟩|⟨a,_⟩) <;> by_contra bad <;>
      have h := strict (show x<y by omega) <;> omega

theorem registered_first_range {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (eqn : 5*x*y*z=p*(y*z+x*z+x*y))
    (base : p%5=1) : 5*x<2*p := by
  have h := (first_range hp p5 hx xy yz eqn).1
  omega

#print axioms repeated_minimum
#print axioms registered_first_range
end SierpinskiOrderedEgyptian
