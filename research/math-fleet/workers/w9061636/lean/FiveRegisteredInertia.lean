import FiveRegisteredSextic

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem wild_centre_identity {A : Type*} [CommRing A] (r₀ r₁ lambda z b d D x : A)
    (hz : z^5=1) (hD : lambda*D=r₁-r₀) (hd : b*d=D) :
    r₁+lambda*(z*b)*(z^4*(x-d))=r₀+lambda*b*x := by
  calc _=r₁+z^5*(lambda*b*(x-d)) := by ring
       _=_ := by rw [hz]; linear_combination -hD-lambda*hd

private theorem tame_centre_identity {A : Type*} [CommRing A] (r₀ z b x : A)
    (hz : z^5=1) : r₀+(z^4-1)*b*(-z*x)=r₀+(z-1)*b*x := by
  linear_combination -(b*x)*hz

theorem inverse_beta {R : Type*} [CommRing R] (a : R) (ha : IsUnit a) :
    ∃ bi : BinaryRing a, betaB a*bi=1 := by
  obtain ⟨u,hu⟩ := ha
  refine ⟨(betaB a)^4*constantHom a (↑(u⁻¹):R),?_⟩
  calc _=(betaB a)^5*constantHom a (↑(u⁻¹):R) := by ring
       _=constantHom a ((↑u:R)*(↑(u⁻¹):R)) := by rw [map_mul,betaB_fifth,hu]; rfl
       _=1 := by simp

theorem registered_galois_roots (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21)
    (i : ℤ_[5]) (hi : i^2= -1) :
    let a := -12*(y:ℤ_[5])
    let T := wildAutomorphism a
    let Q := tameAutomorphism a i hi
    let b := betaB a
    let z := zetaB a
    let u := constant a (k:ℤ_[5])
    ∃ (s : ℤ_[5]) (r D : Fin 5→BinaryRing a),
      sextic u (constant a a)=(Polynomial.X-Polynomial.C (constant a s))*
        (∏j:Fin 5,Polynomial.X-Polynomial.C (r j)) ∧
      T (r 0)=r 1 ∧ Q (r 0)=r 0 ∧ residue a b≠0 ∧
      (z-1)*D 1=r 1-r 0 ∧ residue a (D 1)=residue a b := by
  let a := -12*(y:ℤ_[5])
  let b := betaB a
  let z := zetaB a
  let u := constant a (k:ℤ_[5])
  let T := wildAutomorphism a
  let Q := tameAutomorphism a i hi
  haveI : IsDomain (BinaryRing a) := registered_integral_domain y hc
  obtain ⟨s,r,D,hfac,_,_,hb,hD,hD₀,hmod,hF⟩ := registered_full_sextic y k hc
  have eq0 : (5:BinaryRing a)∣r 0-b := by simpa [b] using hmod 0
  have tc (t:ℤ_[5]) : T (constant a t)=constant a t := binaryWild_constant _ _
  have qc (t:ℤ_[5]) : Q (constant a t)=constant a t := binaryTame_constant _ _ _ _
  have tb : T b=z*b := binaryWild_beta a
  have qb : Q b=b := binaryTame_beta a i hi
  have tw : T (r 0)=r 1 := by
    refine galois_frey_match (residue a) T b (constant a a) u (r 0) (r 1)
      (registered_five_ne_zero y hc) ?_ (tc _) (tc _) (betaB_fifth a) eq0 ?_ (hF 0) (hF 1)
    · simpa [tb,z,map_mul] using hb
    · simpa [tb,b,z,mul_comm] using hmod 1
  have tq : Q (r 0)=r 0 := by
    refine galois_frey_match (residue a) Q b (constant a a) u (r 0) (r 0)
      (registered_five_ne_zero y hc) ?_ (qc _) (qc _) (betaB_fifth a) eq0 ?_ (hF 0) (hF 0)
    · simpa only [qb] using hb
    · simpa only [qb] using eq0
  exact ⟨s,r,D,hfac,tw,tq,hb,hD 1,by simpa using hD₀ 1⟩

/-- In the pointed mixed-characteristic chart, the wild generator sends
(x,v) to (ζ⁴(x−d),ζ²v), and the tame generator to (−ζx,−iv).
On the special fibre these are exactly (x−1,v) and (−x,3v) over F₅. -/
theorem registered_coordinate_inertia (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let b := betaB a
    let z := zetaB a
    let η := eta a
    ∃ (i : ℤ_[5]) (hi : i^2= -1) (r₀ d : BinaryRing a),
      let T := wildAutomorphism a
      let Q := tameAutomorphism a i hi
      (∀x, T r₀ + T ((z-1)*b)*(z^4*(x-d))=r₀+(z-1)*b*x) ∧
      (∀x, Q r₀ + Q ((z-1)*b)*(-z*x)=r₀+(z-1)*b*x) ∧
      (∀v, T (η^5*b^3)*(z^2*v)=(η^5*b^3)*v) ∧
      (∀v, Q (η^5*b^3)*(-constant a i*v)=(η^5*b^3)*v) ∧
      residue a d=1 ∧ residue a z=1 ∧ residue a (-constant a i)=3 := by
  let a := -12*(y:ℤ_[5])
  let b := betaB a
  let z := zetaB a
  let η := eta a
  obtain ⟨i,hi,hcong⟩ := base_sqrt_neg_one
  obtain ⟨_,r,D,_,ht,hq,hb,hDiff,hres⟩ := registered_galois_roots y k hc i hi
  have ha : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨bi,hbi⟩ := inverse_beta a ha
  let d := D 1*bi
  have hd : b*d=D 1 := by
    calc _=D 1*(b*bi) := by dsimp [d]; ring
         _=D 1 := by rw [hbi,mul_one]
  have hrd : residue a d=1 := by
    have H := congrArg (residue a) hd
    rw [map_mul,hres] at H
    exact mul_left_cancel₀ hb (by simpa using H)
  have hin := constant_neg_one a i hi
  have ⟨tord,qord⟩ := normalized_ordinate_action (binaryWild a) (binaryTame a i hi)
    z η b (constant a i) (zetaB_fifth a) (eta_square a) hin
    (binaryWild_eta a) (binaryWild_beta a) (binaryTame_eta a i hi) (binaryTame_beta a i hi)
  refine ⟨i,hi,r 0,d,?_,?_,?_,?_,hrd,residue_zeta a,?_⟩
  · intro x
    rw [ht,map_mul,map_sub,map_one]
    change r 1+(binaryWild a z-1)*binaryWild a b*(z^4*(x-d))=_
    rw [binaryWild_zeta,binaryWild_beta]
    exact wild_centre_identity _ _ _ _ _ _ _ _ (zetaB_fifth a) hDiff hd
  · intro x
    rw [hq,map_mul,map_sub,map_one]
    change r 0+(binaryTame a i hi z-1)*binaryTame a i hi b*(-z*x)=_
    rw [binaryTame_zeta,binaryTame_beta]
    exact tame_centre_identity _ _ _ _ (zetaB_fifth a)
  · intro v
    change binaryWild a (η^5*b^3)*(z^2*v)=_
    rw [tord]
    linear_combination ((η^5*b^3)*v)*(zetaB_fifth a)
  · intro v
    change binaryTame a i hi (η^5*b^3)*(-constant a i*v)=_
    rw [qord]
    linear_combination -((η^5*b^3)*v)*hin
  · obtain ⟨w,hw⟩ := hcong
    have e := congrArg (PadicInt.toZMod : ℤ_[5]→+*ZMod 5) hw
    simp only [map_sub,map_mul,map_ofNat] at e
    have ired : PadicInt.toZMod i=2 := by linear_combination e
    rw [map_neg,residue_constant,ired]
    decide

#print axioms registered_galois_roots
#print axioms registered_coordinate_inertia
end
end BealCM.FiveFibre.IntegralTower
