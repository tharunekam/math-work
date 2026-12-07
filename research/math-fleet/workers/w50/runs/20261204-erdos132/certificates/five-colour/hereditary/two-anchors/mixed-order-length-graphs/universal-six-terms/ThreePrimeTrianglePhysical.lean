import ThreePrimeTriangleEnd
import ThreePrimeTriangleRay

open scoped ComplexConjugate
namespace Erdos132.ThreePrimeTrianglePhysical

variable {R K : Type*} [CommRing R] [Field K]

def pure (n : ℕ) (u : ℂ) : Prop := ∃ eta : ℂ, eta^n=1 ∧ u=eta*conj u

private theorem conj_root {z : ℂ} {n : ℕ} (hn : 0<n) (root : z^n=1) : conj z=z⁻¹ := by
  have non : z≠0 := by intro e; simpa [e,hn.ne'] using root
  apply mul_left_cancel₀ non
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one root hn.ne',
    one_pow,Complex.ofReal_one,mul_inv_cancel₀ non]

private theorem physical_three {n : ℕ} (hn : 0<n) (r t A : ℂ)
    (rr : r^n=1) (tr : t^n=1) (ar : A^n=1) (p : pure n (r-t+A-A^2)) :
    ∃ eta : ℂ, eta^n=1 ∧ r-t+A-A^2=eta/r-eta/t+eta/A-eta/A^2 := by
  obtain ⟨eta,pow,eq⟩ := p
  refine ⟨eta,pow,?_⟩
  rw [map_sub,map_add,map_sub,map_pow,conj_root hn rr,conj_root hn tr,conj_root hn ar] at eq
  simpa only [div_eq_mul_inv,inv_pow,mul_add,mul_sub] using eq

private theorem physical_four {n : ℕ} (hn : 0<n) (s A : ℂ)
    (sr : s^n=1) (ar : A^n=1) (p : pure n (-s+A-A^2+A^3)) :
    ∃ eta : ℂ, eta^n=1 ∧ -s+A-A^2+A^3= -(eta/s)+eta/A-eta/A^2+eta/A^3 := by
  obtain ⟨eta,pow,eq⟩ := p
  refine ⟨eta,pow,?_⟩
  rw [map_add,map_sub,map_add,map_neg,map_pow,map_pow,conj_root hn sr,conj_root hn ar] at eq
  simpa only [div_eq_mul_inv,inv_pow,mul_add,mul_sub,mul_neg] using eq

theorem no_collapsed_terminal
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    {n : ℕ} (hn : 0<n) (en : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (A u s : R) (six : IsPrimitiveRoot (emb s) 6) (sn : (emb s)^n=1) (an : A^n=1) (un : u^n=1)
    (redA : (red A)^2=red A+1) (collapse : red (A-A^2+u)=0) (sred : red s≠0)
    (one : red (A-A^2+u-1)≠0 → pure n (emb (A-A^2+u-1)))
    (second : red (A-A^2+u-s)≠0 → pure n (emb (A-A^2+u-s))) : False := by
  have redU : red u=1 := by
    simp only [map_add,map_sub,map_pow] at collapse
    linear_combination collapse+redA
  have r1 : red (A-A^2+u-1)≠0 := by rw [map_sub,collapse,map_one,zero_sub]; exact neg_ne_zero.mpr one_ne_zero
  have rs : red (A-A^2+u-s)≠0 := by rw [map_sub,collapse,zero_sub]; exact neg_ne_zero.mpr sred
  have first := one r1
  have rest := second rs
  simp only [map_add,map_sub,map_pow,map_one] at first rest
  have Rr : (emb u)^n=1 := by simpa only [map_pow,map_one] using congrArg emb un
  have Ra : (emb A)^n=1 := by simpa only [map_pow,map_one] using congrArg emb an
  have t1 : emb A-(emb A)^2+emb u-1=emb u-1+emb A-(emb A)^2 := by ring
  have ts : emb A-(emb A)^2+emb u-emb s=emb u-emb s+emb A-(emb A)^2 := by ring
  rw [t1] at first
  rw [ts] at rest
  obtain ⟨eta,et,c1⟩ := physical_three hn (emb u) 1 (emb A) Rr (one_pow _) Ra first
  obtain ⟨theta,tt,c2⟩ := physical_three hn (emb u) (emb s) (emb A) Rr sn Ra rest
  exact ThreePrimeTriangleEnd.collapsed_last_step emb inj red three hn en hz A u (emb s)
    eta theta six sn an un et tt redA redU c1 c2

theorem no_surviving_mirror
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    (two : ¬IsUnit (2:R)) {n : ℕ} (hn : 0<n) (en : Even n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) (A : R) (s : Rˣ)
    (six : IsPrimitiveRoot (emb (s:R)) 6) (sn : (emb (s:R))^n=1) (an : A^n=1)
    (gold : (red A)^2=red A+1) (unit : red (A-A^2-1)≠0 → IsUnit (A-A^2-1))
    (spoke : red (A-A^2+A^3-(s:R))≠0 → pure n (emb (A-A^2+A^3-(s:R)))) : False := by
  have sr := ThreePrimeBalance.red_six emb inj red three s six
  have un : red (A-A^2-1)≠0 := by
    intro h
    simp only [map_sub,map_one,map_pow] at h
    apply (one_ne_zero : (1:K)≠0)
    linear_combination three+h+gold
  have nv : red (A-A^2+A^3-(s:R))≠0 := by
    intro h
    simp only [map_sub,map_add,map_pow] at h
    have linear : 2*(red A)+1=0 := by linear_combination h+sr-(red A)*gold
    have same : red A=1 := by linear_combination (red A)*three-linear
    rw [same] at gold
    exact (one_ne_zero : (1:K)≠0) (by linear_combination -gold)
  have actual := spoke nv
  simp only [map_sub,map_add,map_pow] at actual
  have reord : emb A-(emb A)^2+(emb A)^3-emb (s:R)=
      -emb (s:R)+emb A-(emb A)^2+(emb A)^3 := by ring
  rw [reord] at actual
  have Ra : (emb A)^n=1 := by simpa only [map_pow,map_one] using congrArg emb an
  obtain ⟨eta,et,eq⟩ := physical_four hn (emb (s:R)) (emb A) sn Ra actual
  exact ThreePrimeTriangleEnd.pure_last_step emb inj red three two hn en hz A (emb (s:R))
    eta six sn an et gold (unit un) eq

end Erdos132.ThreePrimeTrianglePhysical

#print axioms Erdos132.ThreePrimeTrianglePhysical.no_collapsed_terminal
#print axioms Erdos132.ThreePrimeTrianglePhysical.no_surviving_mirror
