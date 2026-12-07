import PrimeChordIntegral
import SplitCircle

namespace Erdos132.PrimePolygonSpokes
open scoped ComplexConjugate
open Polynomial Erdos132.PrimeChordIntegral Erdos132.PrimeChordResidue
variable {p : ℕ} [hp : Fact p.Prime] {z : ℂ}

def product (x : ℂ) := x*conj x

theorem unit_product {u : ℂ} (unit : ‖u‖=1) : product u=1 := by
  have nz : u≠0:=by intro e;simp [e] at unit
  rw [product,←Complex.inv_eq_conj unit,mul_inv_cancel₀ nz]

theorem product_neg (x : ℂ) : product (-x)=product x := by simp [product]
theorem product_mul (u v : ℂ) : product (u*v)=product u*product v := by
  simp only [product,map_mul];ring

private theorem pow_mod (hz : IsPrimitiveRoot z p) (k : ℕ) : z^k=z^(k%p) := by
  calc
    z^k=z^(k%p+p*(k/p)) := by rw [Nat.mod_add_div]
    _=z^(k%p) := by simp [pow_add,pow_mul,hz.pow_eq_one]

theorem realize_residue (hz : IsPrimitiveRoot z p) {r i a : ℕ}
    (eq : ((r:ZMod p)-(i:ZMod p))^2=(a:ZMod p)^2) :
    product (z^r-z^i)=product (1-z^a) := by
  have unit (k : ℕ) : ‖z^k‖=1:=by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero,one_pow]
  have rule (x y : ℕ) (h : (x:ZMod p)=(y:ZMod p)) : z^x=z^y := by
    have co:=(ZMod.natCast_eq_natCast_iff x y p).mp h
    exact (pow_mod hz x).trans ((congrArg (fun t:ℕ=>z^t) co).trans (pow_mod hz y).symm)
  have factor : ((r:ZMod p)-i-a)*(r-i+a)=0 := by linear_combination eq
  rcases mul_eq_zero.mp factor with plus|minus
  · have e : z^r=z^i*z^a:=by
      rw [←pow_add];apply rule;push_cast;linear_combination plus
    rw [e,show z^i*z^a-z^i=z^i*(-(1-z^a)) by ring,product_mul,unit_product (unit i),one_mul,product_neg]
  · have e : z^i=z^r*z^a:=by
      rw [←pow_add];apply rule;push_cast;linear_combination -minus
    rw [e,show z^r-z^r*z^a=z^r*(1-z^a) by ring,product_mul,unit_product (unit r),one_mul]

theorem normalized (hz : IsPrimitiveRoot z p) {i j : ℕ} (positive : 0<i) (order : i<j) (small : j<p)
    (x : ℂ) (a b c : ℕ)
    (one : product (x-1)=product (1-z^a))
    (two : product (x-z^i)=product (1-z^b))
    (three : product (x-z^j)=product (1-z^c)) : ∃r<p,x=z^r := by
  obtain ⟨F,hF⟩:=from_three hz positive order small x a b c one two three
  have E : (F.eval 1 : ZMod p)=1 := by
    have h:=norm_reduce hz (F:=F-1) (G:=1-X^a)
      (by simpa only [map_sub,map_one,map_pow,aeval_X,hF,product] using one)
    simp only [eval_sub,eval_one,eval_pow,eval_X,one_pow,sub_self,Int.cast_zero,
      Int.cast_sub,Int.cast_one,zero_pow (by decide:2≠0)] at h
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide:2≠0)).mp h)
  obtain ⟨G,rep⟩:=lift_tangent hz F E
  rw [hF] at rep
  let r : ZMod p:=G.eval 1
  have atSite (k e : ℕ) (hit : product (x-z^k)=product (1-z^e)) :
      product (x-z^k)=product (z^r.val-z^k) := by
    have cong:=common_tangent hz G rep k e hit
    have eq : ((r.val:ZMod p)-(k:ZMod p))^2=(e:ZMod p)^2:=by
      simpa only [ZMod.natCast_zmod_val,r] using cong
    exact hit.trans (realize_residue hz eq).symm
  have u (k : ℕ) : ‖z^k‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero,one_pow]
  have nz : z≠0:=by intro v;have h:=u 1;simp [v] at h
  have sq (v : ℂ) (k : ℕ) : SplitCircle.square (v,conj v) (z^k)=product (v-z^k) := by
    rw [SplitCircle.square,product,map_sub,Complex.inv_eq_conj (u k)]
  have at0:=atSite 0 a (by simpa using one)
  have at1:=atSite i b two
  have at2:=atSite j c three
  have d1 : z^i≠z^0:=fun h=>by have v:=hz.pow_inj (by omega : i<p) hp.out.pos h;omega
  have d2 : z^j≠z^0:=fun h=>by have v:=hz.pow_inj small hp.out.pos h;omega
  have d3 : z^i≠z^j:=fun h=>by have v:=hz.pow_inj (by omega : i<p) small h;omega
  have same:=SplitCircle.three_sites_determine (p:=(x,conj x)) (q:=(z^r.val,conj (z^r.val)))
    (pow_ne_zero 0 nz) (pow_ne_zero i nz) (pow_ne_zero j nz) d1 d2 d3
    (by simpa only [sq] using at0) (by simpa only [sq] using at1) (by simpa only [sq] using at2)
  exact ⟨r.val,r.val_lt,congrArg Prod.fst same⟩

end Erdos132.PrimePolygonSpokes
#print axioms Erdos132.PrimePolygonSpokes.realize_residue
#print axioms Erdos132.PrimePolygonSpokes.normalized
