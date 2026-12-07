import Mathlib

namespace Erdos132.RamifiedLeadingNorm

variable {R F : Type*} [CommRing R] [Field F]

/-- The change from Cartesian coordinates to the dyadic diagonal chart. -/
def Q (u v : R) : R := u^2 - 2*u*v + 2*v^2

theorem chart (x y : R) : Q (x+y) y = x^2+y^2 := by
  unfold Q
  ring

/-- A leading coefficient with respect to an arbitrary uniformizer.
The nonzero residue condition is imposed by the callers of uniqueness. -/
def Leading (rho : R →+* F) (pi q : R) (k : ℕ) (d : F) : Prop :=
  ∃ z : R, q = pi^k*z ∧ rho z = d

private theorem level_le [IsDomain R] (rho : R →+* F) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0) {q : R} {k l : ℕ} {d f : F}
    (fn : f ≠ 0) (h : Leading rho pi q k d) (g : Leading rho pi q l f) : k ≤ l := by
  obtain ⟨u,hu,_⟩ := h
  obtain ⟨v,hv,rv⟩ := g
  by_contra! bad
  let m := k-l
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hk : k=l+m := by dsimp [m]; omega
  have hp : pi^l*(pi^m*u)=pi^k*u := by
    rw [hk,pow_add]
    ring
  have eq := mul_left_cancel₀ (pow_ne_zero l pn) (hp.trans (hu.symm.trans hv))
  have rz := congrArg rho eq
  simp only [map_mul,map_pow,pz,zero_pow hm,zero_mul] at rz
  exact fn (rv.symm.trans rz.symm)

/-- The filtration level and nonzero residue of a fixed element are unique.
This does not assume that the uniformizer is two. -/
theorem unique [IsDomain R] (rho : R →+* F) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0) {q : R} {k l : ℕ} {d f : F}
    (dn : d ≠ 0) (fn : f ≠ 0)
    (h : Leading rho pi q k d) (g : Leading rho pi q l f) : k=l ∧ d=f := by
  have levels := Nat.le_antisymm (level_le rho pi pn pz fn h g)
    (level_le rho pi pn pz dn g h)
  subst l
  obtain ⟨u,hu,ru⟩ := h
  obtain ⟨v,hv,rv⟩ := g
  have uv := mul_left_cancel₀ (pow_ne_zero k pn) (hu.symm.trans hv)
  exact ⟨rfl,ru.symm.trans ((congrArg rho uv).trans rv)⟩

/-- The leading coefficient comes from the u-coordinate when its
weighted filtration level is strictly smaller. No divisibility
hypothesis on the other residue digit is needed. -/
theorem even_leading (rho : R →+* F) (pi unit u v : R) (e a b : ℕ)
    (pz : rho pi = 0) (ram : (2:R)=pi^e*unit)
    (small : 2*a < e+2*b) :
    Leading rho pi (Q (pi^a*u) (pi^b*v)) (2*a) ((rho u)^2) := by
  let c := e+a+b-2*a
  let d := e+2*b-2*a
  have hc : c ≠ 0 := by dsimp [c]; omega
  have hd : d ≠ 0 := by dsimp [d]; omega
  have cross : e+a+b=2*a+c := by dsimp [c]; omega
  have tail : e+2*b=2*a+d := by dsimp [d]; omega
  have aa : (pi^a)^2=pi^(2*a) := by rw [←pow_mul,Nat.mul_comm a 2]
  have bb : (pi^b)^2=pi^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  have cp : pi^e*pi^a*pi^b=pi^(2*a)*pi^c := by
    calc
      _ = pi^(e+a+b) := by simp only [pow_add]
      _ = pi^(2*a+c) := by rw [cross]
      _ = _ := pow_add _ _ _
  have dp : pi^e*pi^(2*b)=pi^(2*a)*pi^d := by
    calc
      _ = pi^(e+2*b) := (pow_add _ _ _).symm
      _ = pi^(2*a+d) := by rw [tail]
      _ = _ := pow_add _ _ _
  refine ⟨u^2-pi^c*(unit*u*v)+pi^d*(unit*v^2),?_,?_⟩
  · calc
      Q (pi^a*u) (pi^b*v) =
          (pi^a)^2*u^2-(pi^e*pi^a*pi^b)*(unit*u*v)+
            (pi^e*(pi^b)^2)*(unit*v^2) := by unfold Q; rw [ram]; ring
      _ = _ := by rw [aa,bb,cp,dp]; ring
  · simp only [map_add,map_sub,map_mul,map_pow,pz,zero_pow hc,zero_pow hd,
      zero_mul,sub_zero,add_zero]

/-- The leading coefficient comes from the v-coordinate when its
weighted filtration level is strictly smaller. The residue of the
ramification unit is retained (not assumed to be one). -/
theorem odd_leading (rho : R →+* F) (pi unit u v : R) (e a b : ℕ)
    (pz : rho pi = 0) (ram : (2:R)=pi^e*unit)
    (small : e+2*b < 2*a) :
    Leading rho pi (Q (pi^a*u) (pi^b*v)) (e+2*b) (rho unit*(rho v)^2) := by
  let c := 2*a-(e+2*b)
  let d := a-b
  have hc : c ≠ 0 := by dsimp [c]; omega
  have hd : d ≠ 0 := by dsimp [d]; omega
  have first : 2*a=e+2*b+c := by dsimp [c]; omega
  have cross : e+a+b=e+2*b+d := by dsimp [d]; omega
  have aa : (pi^a)^2=pi^(2*a) := by rw [←pow_mul,Nat.mul_comm a 2]
  have bb : (pi^b)^2=pi^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  have ap : pi^(2*a)=pi^(e+2*b)*pi^c := by
    rw [first,pow_add]
  have cp : pi^e*pi^a*pi^b=pi^(e+2*b)*pi^d := by
    calc
      _ = pi^(e+a+b) := by simp only [pow_add]
      _ = pi^(e+2*b+d) := by rw [cross]
      _ = _ := pow_add _ _ _
  have dp : pi^e*pi^(2*b)=pi^(e+2*b) := (pow_add _ _ _).symm
  refine ⟨pi^c*u^2-pi^d*(unit*u*v)+unit*v^2,?_,?_⟩
  · calc
      Q (pi^a*u) (pi^b*v) =
          (pi^a)^2*u^2-(pi^e*pi^a*pi^b)*(unit*u*v)+
            (pi^e*(pi^b)^2)*(unit*v^2) := by unfold Q; rw [ram]; ring
      _ = _ := by rw [aa,bb,ap,cp,dp]; ring
  · simp only [map_add,map_sub,map_mul,map_pow,pz,zero_pow hc,zero_pow hd,
      zero_mul,sub_zero,zero_add]

private theorem square_inj [CharP F 2] {d f : F} (h : d^2=f^2) : d=f := by
  have ht : (2:F)=0 := CharP.cast_eq_zero F 2
  have hz : (d-f)^2=0 := by
    rw [sub_sq,ht,zero_mul,zero_mul,sub_zero,h]
    calc f^2+f^2=2*f^2 := (two_mul _).symm
         _=0 := by rw [ht,zero_mul]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

/-- Equal even-grade norms recover the exact common leading digit. -/
theorem equal_even [IsDomain R] [CharP F 2] (rho : R →+* F) (pi q : R)
    (pn : pi ≠ 0) (pz : rho pi=0) {a b : ℕ} {d f : F}
    (dn : d ≠ 0) (fn : f ≠ 0)
    (h : Leading rho pi q (2*a) (d^2))
    (g : Leading rho pi q (2*b) (f^2)) : a=b ∧ d=f := by
  obtain ⟨lev,sq⟩ := unique rho pi pn pz (pow_ne_zero 2 dn) (pow_ne_zero 2 fn) h g
  exact ⟨by omega,square_inj sq⟩

/-- Equal odd-grade norms recover the exact common leading digit even
when the ramification unit has arbitrary nonzero residue. -/
theorem equal_odd [IsDomain R] [CharP F 2] (rho : R →+* F) (pi q : R)
    (pn : pi ≠ 0) (pz : rho pi=0) (e : ℕ) {c d f : F}
    (cn : c ≠ 0) (dn : d ≠ 0) (fn : f ≠ 0) {a b : ℕ}
    (h : Leading rho pi q (e+2*a) (c*d^2))
    (g : Leading rho pi q (e+2*b) (c*f^2)) : a=b ∧ d=f := by
  obtain ⟨lev,sq⟩ := unique rho pi pn pz
    (mul_ne_zero cn (pow_ne_zero 2 dn)) (mul_ne_zero cn (pow_ne_zero 2 fn)) h g
  exact ⟨by omega,square_inj (mul_left_cancel₀ cn sq)⟩

/-- Odd ramification is the precise parity hypothesis that prevents
the two leading mechanisms from describing the same nonzero norm. -/
theorem parity_disjoint [IsDomain R] (rho : R →+* F) (pi q : R)
    (pn : pi ≠ 0) (pz : rho pi=0) {e a b : ℕ} (odd : e%2=1)
    {d f : F} (dn : d ≠ 0) (fn : f ≠ 0)
    (h : Leading rho pi q (2*a) d)
    (g : Leading rho pi q (e+2*b) f) : False := by
  have levels := (unique rho pi pn pz dn fn h g).1
  omega

end Erdos132.RamifiedLeadingNorm
#print axioms Erdos132.RamifiedLeadingNorm.chart
#print axioms Erdos132.RamifiedLeadingNorm.unique
#print axioms Erdos132.RamifiedLeadingNorm.even_leading
#print axioms Erdos132.RamifiedLeadingNorm.odd_leading
#print axioms Erdos132.RamifiedLeadingNorm.equal_even
#print axioms Erdos132.RamifiedLeadingNorm.equal_odd
#print axioms Erdos132.RamifiedLeadingNorm.parity_disjoint
