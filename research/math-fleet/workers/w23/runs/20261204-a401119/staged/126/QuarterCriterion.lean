import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuarterRectangle
import Mathlib

namespace MathFleet.W23.A401119

theorem quarter_eight_of_local_square {n m d : ℕ}
    (rest : ∀ a : GaloisField 2 n, a^(2^m)=a → a^d=a⁻¹)
    {u : GaloisField 2 n} (uq : u^(2^m)=u+1) (sq : (u^d)^d=u+1) :
    8≤OMA.S_oeis_a401119.diffUnif n d := by
  let K:=GaloisField 2 n
  let F:=iterateFrobenius K 2 m
  change F u=u+1 at uq
  let p:=u^d+(u+1)^d
  have swap : F (u+1)=u := by rw [map_add,map_one,uq,CharTwo.add_cancel_right]
  have fp : F p=p := by
    dsimp only [p]
    rw [map_add,map_pow,map_pow,swap,uq,add_comm]
  have sqq : ((u+1)^d)^d=u := by
    have h:=congrArg (fun a : K => F a) sq
    simpa only [map_pow,uq,swap] using h
  have neq (a : K) : a≠a+1 := fun e => zero_ne_one (add_left_cancel ((add_zero a).trans e))
  have pn : p≠0 := by
    intro e
    have up : u^d=(u+1)^d := CharTwo.add_eq_zero.mp e
    exact neq u ((sq.symm.trans ((congrArg (fun a : K => a^d) up).trans sqq)).symm)
  let v:=u^d/p
  have f0 : u^d=p*v := by dsimp only [v]; field_simp [pn]
  have f1 : (u+1)^d=p*(v+1) := by
    rw [mul_add,← f0,mul_one]
    dsimp only [p]
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have vq : F v=v+1 := by
    change F (u^d/p)=v+1
    rw [map_div₀,map_pow,uq,fp]
    apply (div_eq_iff pn).mpr
    rw [f1,mul_comm]
  have g0 : v^d=p*(u+1) := by
    dsimp only [v]
    rw [div_pow,rest _ fp,sq,div_inv_eq_mul,mul_comm]
  have g1 : (v+1)^d=p*u := by
    have h:=congrArg (fun a : K => F a) g0
    simpa only [map_pow,map_mul,vq,fp,swap] using h
  have vne : u≠v := by
    intro e
    apply neq u
    apply mul_left_cancel₀ pn
    calc
      p*u=p*v := congrArg (fun a : K => p*a) e
      _=u^d := f0.symm
      _=v^d := congrArg (fun a : K => a^d) e
      _=p*(u+1) := g0
  have vne' : u≠v+1 := by
    intro e
    have vu : v=u+1 := by rw [e,CharTwo.add_cancel_right]
    have he : p*u=p*(u+1) := by
      calc
        p*u=(v+1)^d := g1.symm
        _=u^d := by rw [← e]
        _=p*(u+1) := f0.trans (congrArg (fun a : K=>p*a) vu)
    exact neq u (mul_left_cancel₀ pn he)
  exact quarter_rectangle_eight rest uq vq vne vne' f0 f1 g0 g1

theorem quarter_modulus_square {m d g : ℕ} (hm : 0 < m)
    (hn : 2^m-1∣d+1) (hg : g∣2^m+1) (hs : g∣d^2+1) :
    Nat.ModEq ((2^m-1)*g) (d^2) (2^m) := by
  let q:=2^m
  have qp : 0 < q := Nat.two_pow_pos m
  have cp : Nat.Coprime (q-1) g := (parity_factors_coprime hm).coprime_dvd_right hg
  apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
  constructor
  · have dh : (d:ZMod (q-1))+(1:ZMod (q-1))=0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (d+1) (q-1)).mpr hn
    have low : (d:ZMod (q-1))= -1 := eq_neg_of_add_eq_zero_left dh
    have qq : (q:ZMod (q-1))=1 := calc
      (q:ZMod (q-1))=((q-1+1:ℕ):ZMod (q-1)) := by rw [Nat.sub_add_cancel qp]
      _=1 := by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((d^2:ℕ):ZMod (q-1))=(q:ZMod (q-1))
    rw [Nat.cast_pow,low,qq]
    ring
  · have d' : ((d^2:ℕ):ZMod g)+1=0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (d^2+1) g).mpr hs
    have q' : (q:ZMod g)+1=0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (q+1) g).mpr hg
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel (d'.trans q'.symm))

theorem quarter_local_gcd_eight {m d : ℕ} (hm : 0 < m) (hd : d≠0)
    (hn : 2^m-1∣d+1) (hg : 1 < Nat.gcd (d^2+1) (2^m+1)) :
    8≤OMA.S_oeis_a401119.diffUnif (m+m) d := by
  let q:=2^m
  let g:=Nat.gcd (d^2+1) (q+1)
  have qp : 0 < q := Nat.two_pow_pos m
  have hdiv : g∣q+1 := Nat.gcd_dvd_right _ _
  have hsq : g∣d^2+1 := Nat.gcd_dvd_left _ _
  obtain ⟨v,v0,v1,vg,_⟩:=mixed_circle_divisor_witness hm hg hdiv
  have full : v^(q+1)=1 := by
    obtain ⟨j,hj⟩:=hdiv
    rw [hj,pow_mul,vg,one_pow]
  obtain ⟨u,uq,rat⟩:=direction_from_circle_generator (m:=m) full v1
  have u0 : u≠0 := by
    intro e
    rw [e,zero_pow (Nat.ne_of_gt qp),zero_add] at uq
    exact zero_ne_one uq
  have uv : u^(q-1)=v := by
    apply mul_right_cancel₀ u0
    rw [← pow_succ,Nat.sub_add_cancel qp,uq]
    exact (div_eq_iff u0).mp rat
  have order : u^((q-1)*g)=1 := by rw [pow_mul,uv,vg]
  have localSq : (u^d)^d=u+1 := by
    rw [← pow_mul,← pow_two d]
    exact (pow_eq_pow_of_modEq order (quarter_modulus_square hm hn hdiv hsq)).trans uq
  apply quarter_eight_of_local_square ?_ uq localSq
  intro a af
  by_cases a0 : a=0
  · rw [a0,zero_pow hd,inv_zero]
  have am : a^(q-1)=1 := by
    apply mul_right_cancel₀ a0
    rw [← pow_succ,Nat.sub_add_cancel qp,af,one_mul]
  obtain ⟨j,hj⟩:=hn
  apply mul_right_cancel₀ a0
  rw [← pow_succ,hj,pow_mul,am,one_pow,inv_mul_cancel₀ a0]

theorem quarter_local_gcd_necessary {m d : ℕ} (hm : 0 < m) (hd : d≠0)
    (hn : 2^m-1∣d+1) (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4) :
    Nat.gcd (d^2+1) (2^m+1)≤1 := by
  by_contra! h
  have he:=quarter_local_gcd_eight hm hd hn h
  omega

theorem quarter_twenty_4091 : 8≤OMA.S_oeis_a401119.diffUnif 20 4091 :=
  quarter_local_gcd_eight (m:=10) (by decide) (by decide) (by decide) (by decide)

theorem quarter_seventy_281 : 8≤OMA.S_oeis_a401119.diffUnif 70 893353197541 :=
  quarter_local_gcd_eight (m:=35) (by decide) (by decide) (by decide) (by decide)

end MathFleet.W23.A401119
