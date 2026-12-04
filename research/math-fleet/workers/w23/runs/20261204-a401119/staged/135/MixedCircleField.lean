import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.MixedCircleSum
import Mathlib

namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K]

def mixedCircleX (v e : K) := (e*v+1)/(v+1)^2
def mixedCircleR (v : K) := v/(v+1)^2

theorem mixed_x_add [CharP K 2] (v e : K) (h : v+1≠0) :
    mixedCircleX v e+1 = v*(v+e)/(v+1)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 h)).mpr
  rw [mixedCircleX,add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  have hc : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination (v+1)*hc

theorem mixed_prod [CharP K 2] (v e : K) (h : v+1≠0) (he : e≠0) :
    mixedCircleX v e*(mixedCircleX v e+1) =
      e*(mixedCircleR v+(e+e⁻¹)*(mixedCircleR v)^2) := by
  rw [mixed_x_add v e h,mixedCircleX,mixedCircleR]
  have hh:=pow_ne_zero 2 h
  rw [as_square_add,one_pow] at hh ⊢
  field_simp [hh,he]
  ring

theorem mixed_frob_ratios [CharP K 2] {m : ℕ} {v e : K}
    (v0 : v≠0) (e0 : e≠0) (v1 : v+1≠0)
    (fv : v^(2^m)=v⁻¹) (fe : e^(2^m)=e⁻¹) :
    (mixedCircleX v e)^(2^m)=(v/e)*mixedCircleX v e ∧
      (mixedCircleX v e+1)^(2^m)=(e*v)⁻¹*(mixedCircleX v e+1) := by
  let F:=iterateFrobenius K 2 m
  change F v=v⁻¹ at fv
  change F e=e⁻¹ at fe
  have hi : v⁻¹+1=(v+1)/v := by field_simp [v0]; ring
  constructor
  · change F (mixedCircleX v e)=(v/e)*mixedCircleX v e
    simp only [mixedCircleX,map_div₀,map_add,map_mul,map_pow,map_one,fe,fv,hi]
    field_simp [v0,e0,v1]
    ring
  · change F (mixedCircleX v e+1)=(e*v)⁻¹*(mixedCircleX v e+1)
    rw [mixed_x_add v e v1]
    simp only [map_div₀,map_mul,map_add,map_pow,map_one,fe,fv,hi]
    field_simp [v0,e0,v1]
    ring

theorem mixed_character_of_ratio {m d H : ℕ} {x a : K}
    (hx : x≠0) (hr : x^(2^m)=a*x) (he : d+1=(2^m-1)*H) :
    x^(d+1)=a^H := by
  have hpow : x^(2^m-1)=a := by
    apply mul_right_cancel₀ hx
    rw [← pow_succ,show 2^m-1+1=2^m by have := Nat.two_pow_pos m; omega,hr]
  rw [he,pow_mul,hpow]

theorem mixed_r_trace [CharP K 2] {m : ℕ} {v : K}
    (v0 : v≠0) (v1 : v+1≠0) (fv : v^(2^m)=v⁻¹) :
    (mixedCircleR v)^(2^m)=mixedCircleR v ∧ asTraceSum m (mixedCircleR v)=1 := by
  let F:=iterateFrobenius K 2 m
  change F v=v⁻¹ at fv
  let z:K:=(v+1)⁻¹
  have he : z^2+z=mixedCircleR v := by
    calc
      z^2+z=(1+(v+1))/(v+1)^2 := by
        dsimp [z]; field_simp [v1]
      _=mixedCircleR v := by
        rw [mixedCircleR,show (1:K)+(v+1)=v by rw [add_comm v 1,← add_assoc,CharTwo.add_self_eq_zero,zero_add]]
  have hi : v⁻¹+1=(v+1)/v := by field_simp [v0]; ring
  have fz : F z=z+1 := by
    dsimp only [z]
    rw [map_inv₀,map_add,map_one,fv,hi,inv_div]
    field_simp [v1]
    have hc : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination -hc
  constructor
  · change F (mixedCircleR v)=mixedCircleR v
    rw [← he,map_add,map_pow,fz,as_square_add,one_pow]
    have hc : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination hc
  · rw [← he,asTraceSum_artinSchreier]
    change F z+z=1
    rw [fz,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

end

section

theorem mixed_conjugate_pair_six {n m d : ℕ} {x y b c : GaloisField 2 n}
    (hb : iterateFrobenius (GaloisField 2 n) 2 m b=b)
    (hc : iterateFrobenius (GaloisField 2 n) 2 m c≠c) (c1 : c≠1)
    (dx : (x+1)^d+x^d=b) (dy : (y+1)^d+y^d=b)
    (tx : (x^2+x)^(d+1)=c) (ty : (y^2+y)^(d+1)=1) :
    6≤OMA.S_oeis_a401119.diffUnif n d := by
  let F:=iterateFrobenius (GaloisField 2 n) 2 m
  change F b=b at hb
  change F c≠c at hc
  have dx' : (F x+1)^d+(F x)^d=b := by
    simpa only [map_add,map_pow,map_one,hb] using congrArg (fun z => F z) dx
  have tx' : ((F x)^2+F x)^(d+1)=F c := by
    simpa only [map_add,map_pow] using congrArg (fun z => F z) tx
  have fc1 : F c≠1 := fun h => c1 (F.injective (h.trans (map_one F).symm))
  have sep {a b' p q : GaloisField 2 n} (ha : a^(d+1)=p) (hb' : b'^(d+1)=q)
      (hn : p≠q) : a≠b' := fun e => hn (ha.symm.trans
        ((congrArg (fun z : GaloisField 2 n => z^(d+1)) e).trans hb'))
  exact (six_fiber_of_three_pairs d b x (F x) y dx dx' dy (sep tx tx' hc.symm)
    (sep tx ty c1) (sep tx' ty fc1)).trans
    (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero)

theorem mixed_six_of_selected {m d H : ℕ} (hm : 0 < m)
    (hd : d+1=(2^m-1)*H) {v u : GaloisField 2 (m+m)}
    (v0 : v≠0) (v1 : v≠1) (u0 : u≠0) (u1 : u≠1)
    (fv : v^(2^m)=v⁻¹) (fu : u^(2^m)=u⁻¹)
    (vh : v^H=1) (uh : u^H=u⁻¹)
    (htrace : asTraceSum m (mixedCircleR v*(u+u⁻¹))=1) :
    6≤OMA.S_oeis_a401119.diffUnif (m+m) d := by
  let K:=GaloisField 2 (m+m)
  let F:=iterateFrobenius K 2 m
  let e:=u^2
  let r:=mixedCircleR v
  let x:=mixedCircleX v e
  let t:=r+(e+e⁻¹)*r^2
  have sqinj : Function.Injective (fun a : K => a^2) := (frobenius K 2).injective
  have e0 : e≠0 := pow_ne_zero 2 u0
  have e1 : e≠1 := fun h => u1 (sqinj (h.trans (one_pow 2).symm))
  have e2 : e^2≠1 := fun h => e1 (sqinj (h.trans (one_pow 2).symm))
  have invne : e⁻¹≠e := by
    intro he
    apply e2
    have eq:=inv_mul_cancel₀ e0
    rw [he] at eq
    simpa only [pow_two] using eq
  have fe : F e=e⁻¹ := by
    change F u=u⁻¹ at fu
    dsimp only [e]
    rw [map_pow,fu,inv_pow]
  have eh : e^H=e⁻¹ := by
    calc
      (u^2)^H=(u^H)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _=(u^2)⁻¹ := by rw [uh,inv_pow]
  have vp : v+1≠0 := fun eq => v1 (CharTwo.add_eq_zero.mp eq)
  have ev1 : e*v≠1 := by
    intro eq
    have aug:=congrArg (fun a : K => a^H) eq
    rw [mul_pow,eh,vh,mul_one,one_pow] at aug
    exact e1 (inv_eq_one.mp aug)
  have ve : v≠e := by
    intro eq
    have heq : e^H=1 := eq ▸ vh
    exact e1 (inv_eq_one.mp (eh.symm.trans heq))
  have x0 : x≠0 := div_ne_zero (fun h => ev1 (CharTwo.add_eq_zero.mp h)) (pow_ne_zero 2 vp)
  have x1 : x+1≠0 := by
    dsimp only [x]
    rw [mixed_x_add v e vp]
    exact div_ne_zero (mul_ne_zero v0 (fun h => ve (CharTwo.add_eq_zero.mp h))) (pow_ne_zero 2 vp)
  have hp : x*(x+1)=e*t := mixed_prod v e vp e0
  have t0 : t≠0 := by
    intro eq
    exact mul_ne_zero x0 x1 (hp.trans (by rw [eq,mul_zero]))
  have rr:=mixed_r_trace v0 vp fv
  change F r=r ∧ asTraceSum m r=1 at rr
  have ft : F t=t := by
    dsimp only [t]
    rw [map_add,map_mul,map_pow,map_add,map_inv₀,rr.1,fe,inv_inv,add_comm e⁻¹ e]
  have tsq : (e+e⁻¹)*r^2=(r*(u+u⁻¹))^2 := by
    rw [mul_pow,as_square_add,← inv_pow]
    ring
  have tt : asTraceSum m t=0 := by
    dsimp only [t]
    rw [asTraceSum_add,tsq,asTraceSum_square,rr.2,htrace,one_pow]
    exact CharTwo.add_self_eq_zero (1 : K)
  obtain ⟨y,fy,hy⟩ := (as_exists_fixed_root_iff hm (show t^(2^m)=t from ft)).mpr tt
  have yy : y*(y+1)=t := (by ring : y*(y+1)=y^2+y).trans hy
  have y0 : y≠0 := fun h => t0 (yy.symm.trans (by rw [h,zero_mul]))
  have y1 : y+1≠0 := fun h => t0 (yy.symm.trans (by rw [h,mul_zero]))
  have ratios:=mixed_frob_ratios v0 e0 vp fv (show e^(2^m)=e⁻¹ from fe)
  have cx : x^(d+1)=e := by
    rw [mixed_character_of_ratio x0 ratios.1 hd,div_pow,vh,eh,one_div,inv_inv]
  have cx' : (x+1)^(d+1)=e := by
    rw [mixed_character_of_ratio x1 ratios.2 hd,inv_pow,mul_pow,eh,vh,mul_one,inv_inv]
  have cy : y^(d+1)=1 := by
    rw [mixed_character_of_ratio y0 (a:=1) (by rw [one_mul]; exact fy) hd,one_pow]
  have cy' : (y+1)^(d+1)=1 := by
    rw [mixed_character_of_ratio y1 (a:=1) (by rw [one_mul,add_pow_char_pow,one_pow,fy]) hd,one_pow]
  have cancel (z : K) : z+(z+1)=1  := by
    calc
      z+(z+1)=(z+z)+1 := (add_assoc z z 1).symm
      _=0+1 := congrArg (fun w : K => w+1) (CharTwo.add_self_eq_zero z)
      _=1 := zero_add 1
  apply mixed_conjugate_pair_six (m:=m) (x:=x) (y:=y) (b:=t⁻¹) (c:=e^2)
  · change F t⁻¹=t⁻¹
    rw [map_inv₀,ft]
  · change F (e^2)≠e^2
    rw [map_pow,fe]
    exact fun h => invne (sqinj h)
  · exact e2
  · apply inverse_twist_derivative t0 x0 x1 cx cx'
    rw [← mul_add,cancel,mul_one,hp,mul_comm]
  · apply inverse_twist_derivative t0 y0 y1 cy cy'
    rw [one_mul,one_mul,cancel,mul_one,yy]
  · rw [inverse_twist_tag,cx,cx',pow_two]
  · rw [inverse_twist_tag,cy,cy',one_mul]

end

end MathFleet.W23.A401119
