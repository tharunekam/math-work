import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.MixedCircleField
import Mathlib

namespace MathFleet.W23.A401119

theorem direction_circle_unit_generator {m : ℕ} (hm : 0 < m) :
    ∃ a : (GaloisField 2 (m+m))ˣ, orderOf a=2^m+1 := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.two_pow_pos m
  have hp : 0 < m+m := by omega
  obtain ⟨g,hg⟩:=(isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
  have order : orderOf g=q*q-1 := by rw [hg,Nat.card_units,GaloisField.card 2 (m+m) hp.ne',pow_add]
  have fact : q*q-1=(q+1)*(q-1) := by
    have a : q-1+1=q := Nat.sub_add_cancel qp
    have paired : (q+1)*(q-1)+1=q*q := calc
      _ = q*(q-1)+(q-1+1) := by ring
      _ = q*(q-1)+q := by rw [a]
      _ = q*(q-1+1) := by rw [mul_add,mul_one]
      _ = q*q := by rw [a]
    omega
  refine ⟨g^(orderOf g/(q+1)),orderOf_pow_orderOf_div ?_ ?_⟩
  · rw [hg];exact Nat.card_pos.ne'
  · exact ⟨q-1,order.trans fact⟩

theorem mixed_circle_divisor_witness {m A : ℕ} (hm : 0 < m) (hA : 1 < A)
    (hdiv : A ∣ 2^m+1) : ∃ z : GaloisField 2 (m+m),
      z≠0 ∧ z≠1 ∧ z^A=1 ∧ z^(2^m)=z⁻¹ := by
  let K:=GaloisField 2 (m+m)
  obtain ⟨c,hc⟩:=direction_circle_unit_generator hm
  have hn : orderOf c≠0 := fun h0 => Nat.succ_ne_zero (2^m) (hc.symm.trans h0)
  let u:=c^(orderOf c/A)
  have horder : orderOf u=A := orderOf_pow_orderOf_div hn (hc.symm ▸ hdiv)
  have hUA : u^A=1 := by rw [← horder,pow_orderOf_eq_one]
  have hu : (u:K)^A=1 := congrArg Units.val hUA
  obtain ⟨j,hj⟩:=hdiv
  have full : (u:K)^(2^m+1)=1 := by rw [hj,pow_mul,hu,one_pow]
  refine ⟨u,u.ne_zero,?_,hu,?_⟩
  · intro e
    have ew : u=1 := Units.ext e
    rw [ew,orderOf_one] at horder
    omega
  · apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ,full,inv_mul_cancel₀ u.ne_zero]

theorem mixed_gcd_six {m d H : ℕ} (hm : 0 < m)
    (hd : d+1=(2^m-1)*H)
    (hA : 1 < Nat.gcd H (2^m+1)) (hB : 1 < Nat.gcd (H+1) (2^m+1)) :
    6 ≤ OMA.S_oeis_a401119.diffUnif (m+m) d := by
  let A:=Nat.gcd H (2^m+1)
  let B:=Nat.gcd (H+1) (2^m+1)
  have aN : A ∣ 2^m+1 := Nat.gcd_dvd_right _ _
  have bN : B ∣ 2^m+1 := Nat.gcd_dvd_right _ _
  obtain ⟨v,v0,v1,va,vq⟩:=mixed_circle_divisor_witness hm hA aN
  obtain ⟨z,z0,z1,zb,zq⟩:=mixed_circle_divisor_witness hm hB bN
  have evenq : 2^m%2=0 := by
    cases m with
    | zero => omega
    | succ j => simp [pow_succ]
  have oddB : B%2=1 := by
    by_contra h
    have he : 2 ∣ B := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have he' := Nat.mod_eq_zero_of_dvd (dvd_trans he bN)
    omega
  let j:=B/2
  have len : 2*j+1=B := by dsimp [j]; omega
  have vr:=mixed_r_trace v0 (fun h => v1 (CharTwo.add_eq_zero.mp h)) vq
  obtain ⟨i,_,sel⟩:=exists_mixed_circle_trace_selector (m:=m) (j:=j) z0 z1
    (by rw [len];exact zb) zq vr.1 vr.2
  let u:=z^(i+1)
  have sel' : asTraceSum m (mixedCircleR v*(u+u⁻¹))=1 := by
    simpa only [u,inv_pow] using sel
  have u1 : u≠1 := by
    intro e
    rw [e,inv_one,CharTwo.add_self_eq_zero (1 : GaloisField 2 (m+m)),mul_zero] at sel'
    have zero : asTraceSum m (0:GaloisField 2 (m+m))=0 := by simp [asTraceSum]
    exact zero_ne_one (zero.symm.trans sel')
  have hu0 : u≠0 := pow_ne_zero _ z0
  have qu : u^(2^m)=u⁻¹ := by
    calc
      (z^(i+1))^(2^m)=(z^(2^m))^(i+1) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _=_ := by rw [zq,inv_pow]
  obtain ⟨iA,hiA⟩:A ∣ H:=Nat.gcd_dvd_left _ _
  have vH : v^H=1 := by rw [hiA,pow_mul,va,one_pow]
  obtain ⟨iB,hiB⟩:B ∣ H+1:=Nat.gcd_dvd_left _ _
  have zH : z^(H+1)=1 := by rw [hiB,pow_mul,zb,one_pow]
  have uH : u^(H+1)=1 := calc
    (z^(i+1))^(H+1)=(z^(H+1))^(i+1) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _=1 := by rw [zH,one_pow]
  apply mixed_six_of_selected hm hd v0 v1 hu0 u1 vq qu vH ?_ sel'
  apply mul_right_cancel₀ hu0
  rw [← pow_succ,uH,inv_mul_cancel₀ hu0]

theorem mixed_gcd_necessary {m d H : ℕ} (hm : 0 < m)
    (hd : d+1=(2^m-1)*H) (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4) :
    Nat.gcd H (2^m+1)≤1 ∨ Nat.gcd (H+1) (2^m+1)≤1 := by
  by_contra! h
  have hh:=mixed_gcd_six hm hd h.1 h.2
  omega

theorem mixed_gcd_twenty : 6≤OMA.S_oeis_a401119.diffUnif 20 587201 :=
  mixed_gcd_six (m:=10) (H:=574) (by decide) (by decide) (by decide) (by decide)

end MathFleet.W23.A401119

