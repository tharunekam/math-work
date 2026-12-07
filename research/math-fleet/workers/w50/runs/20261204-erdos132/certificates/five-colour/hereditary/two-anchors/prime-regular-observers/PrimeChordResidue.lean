import CyclotomicSplitModel

namespace Erdos132.PrimeChordResidue
open Polynomial
open scoped ComplexConjugate
open Erdos132.CyclotomicSplitModel

variable {p : ℕ} [hp : Fact p.Prime] {z : ℂ}

/-- Any complex equality between integral polynomial coordinates reduces at the ramified prime. -/
theorem reduce_eq (hz : IsPrimitiveRoot z p) {F G : ℤ[X]}
    (equal : aeval z F=aeval z G) :
    (F.eval 1 : ZMod p)=(G.eval 1 : ZMod p) := by
  have divides : cyclotomic p ℤ ∣ F-G := by
    rw [cyclotomic_eq_minpoly hz hp.out.pos]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.out.pos)
    rw [map_sub,sub_eq_zero]
    exact equal
  obtain ⟨Q,hQ⟩:=divides
  have value : (cyclotomic p ℤ).eval 1=(p:ℤ) := by
    rw [cyclotomic_prime]
    simp
  have h:=congrArg (fun f : ℤ[X] => f.eval 1) hQ
  simp only [eval_sub,eval_mul,value] at h
  have e:=congrArg (fun t : ℤ => (t : ZMod p)) h
  simpa using e

theorem conjugate_coordinate (F : ℤ[X]) (u : ℂ) :
    conj (aeval u F)=aeval (conj u) F := by
  induction F using Polynomial.induction_on' with
  | add f g h k => simp only [map_add,h,k]
  | monomial n a => simp [aeval_monomial]

theorem norm_reduce (hz : IsPrimitiveRoot z p) {F G : ℤ[X]}
    (equal : aeval z F * conj (aeval z F) = aeval z G * conj (aeval z G)) :
    (F.eval 1 : ZMod p)^2=(G.eval 1 : ZMod p)^2 := by
  have un : ‖z‖=1:=Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero
  have nz : z≠0:=by intro e; simp [e] at un
  have inv : z^(p-1)=conj z := by
    rw [←Complex.inv_eq_conj un]
    apply (mul_right_cancel₀ nz)
    rw [←pow_succ,Nat.sub_add_cancel (by have:=hp.out.two_le;omega),hz.pow_eq_one,inv_mul_cancel₀ nz]
  let bar (f : ℤ[X]) := f.comp (X^(p-1))
  have ev (f : ℤ[X]) : aeval z (bar f)=conj (aeval z f) := by
    rw [conjugate_coordinate]
    simp [bar,aeval_def,eval₂_comp',inv]
  have fixed (f : ℤ[X]) : (bar f).eval 1=f.eval 1 := by simp [bar]
  have e:=reduce_eq hz (F:=F*bar F) (G:=G*bar G) (by simpa only [map_mul,ev] using equal)
  simpa only [eval_mul, fixed, Int.cast_mul, pow_two] using e

/-- Division by ζ−1 stays in the integral polynomial coordinate ring. -/
theorem lift_tangent (hz : IsPrimitiveRoot z p) (F : ℤ[X])
    (one : (F.eval 1 : ZMod p)=1) :
    ∃G : ℤ[X], aeval z F=1+(z-1)*aeval z G := by
  have zero : (((F.eval 1)-1 : ℤ) : ZMod p)=0 := by simp [one]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (F.eval 1-1) p).mp zero
  let W : ℤ[X]:=F-1-C k * cyclotomic p ℤ
  have value : (cyclotomic p ℤ).eval 1=(p:ℤ) := by rw [cyclotomic_prime];simp
  have isroot : W.IsRoot 1 := by
    change W.eval 1=0
    simp only [W,eval_sub,eval_one,eval_mul,eval_C,value]
    linear_combination hk
  obtain ⟨G,hG⟩:=dvd_iff_isRoot.mpr isroot
  have hz0 : aeval z (cyclotomic p ℤ)=0:=eval_zero hp.out.pos hz
  have e:=congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) hG
  simp only [W,map_sub,map_mul,map_one,aeval_C,aeval_X,hz0,mul_zero,sub_zero] at e
  exact ⟨G,by linear_combination e⟩

def geom (k : ℕ) : ℤ[X] := ∑j∈Finset.range k,X^j
theorem geom_one (k : ℕ) : (geom k).eval 1=k := by simp [geom]
theorem geom_at (k : ℕ) (u : ℂ) : aeval u (geom k)*(u-1)=u^k-1 := by
  simpa [geom] using geom_sum_mul u k

/-- One observer supplies one residue class shared by every old spoke. -/
theorem common_tangent (hz : IsPrimitiveRoot z p) (G : ℤ[X]) {x : ℂ}
    (rep : x=1+(z-1)*aeval z G) (i a : ℕ)
    (old : (x-z^i)*conj (x-z^i)=(1-z^a)*conj (1-z^a)) :
    ((G.eval 1 : ZMod p)-(i:ZMod p))^2=(a:ZMod p)^2 := by
  have nz : z-1≠0:=sub_ne_zero.mpr (by simpa using hz.pow_ne_one_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt)
  have nc : conj (z-1)≠0:=by
    intro e
    apply nz
    simpa using congrArg (fun v : ℂ => conj v) e
  have one : x-z^i=(z-1)*aeval z (G-geom i) := by
    rw [rep,map_sub];linear_combination (geom_at i z)
  have two : 1-z^a=-(z-1)*aeval z (geom a) := by linear_combination (geom_at a z)
  rw [one,two] at old
  simp only [map_mul,map_neg] at old
  have cancel : aeval z (G-geom i)*conj (aeval z (G-geom i))=
      aeval z (geom a)*conj (aeval z (geom a)) := by
    apply (mul_left_cancel₀ (mul_ne_zero nz nc))
    linear_combination old
  simpa only [eval_sub,geom_one,Int.cast_sub,Int.cast_natCast] using norm_reduce hz cancel

end Erdos132.PrimeChordResidue
#print axioms Erdos132.PrimeChordResidue.reduce_eq
#print axioms Erdos132.PrimeChordResidue.norm_reduce
#print axioms Erdos132.PrimeChordResidue.lift_tangent
#print axioms Erdos132.PrimeChordResidue.common_tangent
