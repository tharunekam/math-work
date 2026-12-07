import MannFourTerms
import ThreePrimeLastOrder
import ThreePrimeTriangleFirst

namespace Erdos132.ThreePrimeTriangleEnd
open Erdos132.ThreePrimeTorsion Erdos132.ThreePrimeLastOrder Erdos132.MannFourSlots
variable {R K C : Type*} [CommRing R] [Field K] [Field C] [CharZero C]

theorem collapsed_last_step
    (emb : R →+* C) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    {n : ℕ} (hn : 0<n) (en : Even n) {z : C} (hz : IsPrimitiveRoot z n)
    (a u : R) (s eta theta : C) (six : IsPrimitiveRoot s 6) (sn : s^n=1)
    (an : a^n=1) (un : u^n=1) (et : eta^n=1) (tt : theta^n=1)
    (redA : (red a)^2=red a+1) (redU : red u=1)
    (first : emb u-1+emb a-(emb a)^2=eta/(emb u)-eta/1+eta/(emb a)-eta/(emb a)^2)
    (second : emb u-s+emb a-(emb a)^2=theta/(emb u)-theta/s+theta/(emb a)-theta/(emb a)^2) :
    False := by
  let A := emb a
  let r := emb u
  have Aroot : A^n=1 := by simpa only [A,map_pow,map_one] using congrArg emb an
  have rroot : r^n=1 := by simpa only [r,map_pow,map_one] using congrArg emb un
  obtain ⟨h,eight⟩ := lift_order emb inj red three (by decide : Nat.Coprime 3 8) n hn a an
    (residue_eight (red a) three redA)
  have one : IsPrimitiveRoot (red u) 1 := by rw [redU]; exact IsPrimitiveRoot.one
  obtain ⟨k,pr⟩ := lift_order emb inj red three (by decide : Nat.Coprime 3 1) n hn u un one
  have rk : r^(3^k)=1 := by simpa only [r,pow_one] using pr.pow_eq_one
  have rex : r^(2*3^(k+1))=1 := by
    have index : 2*3^(k+1)=3^k*6 := by rw [pow_succ]; ring
    rw [index,pow_mul,rk,one_pow]
  have sex : s^(2*3^(k+1))=1 := by
    have index : 2*3^(k+1)=6*3^k := by rw [pow_succ]; ring
    rw [index,pow_mul,six.pow_eq_one,one_pow]
  obtain ⟨e,divide,even,rr,sr,four⟩ := separating_exponent h (k+1) eight rex sex
  have firstAlt := three_terms hn en hz r 1 A eta rroot (one_pow n) Aroot et
    divide even rr (one_pow e) four first
  have r0 : r≠0 := by intro h; simpa [h,hn.ne'] using rroot
  have r1 : r=1 := firstAlt.resolve_right (by intro bad; apply r0; linear_combination bad)
  have secondAlt := three_terms hn en hz r s A theta rroot sn Aroot tt
    divide even rr sr four second
  have s1 : s≠1 := six.ne_one (by decide)
  rcases secondAlt with equal | last
  · exact s1 (equal.symm.trans r1)
  · have s2 : s=2 := by linear_combination r1-last
    have bad := sixth_quadratic six
    rw [s2] at bad
    norm_num at bad

theorem pure_last_step
    (emb : R →+* C) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    (two : ¬IsUnit (2:R)) {n : ℕ} (hn : 0<n) (en : Even n) {z : C}
    (hz : IsPrimitiveRoot z n)
    (a : R) (s eta : C) (six : IsPrimitiveRoot s 6) (sn : s^n=1) (an : a^n=1)
    (et : eta^n=1) (redA : (red a)^2=red a+1) (unit : IsUnit (a-a^2-1))
    (equation : -s+emb a-(emb a)^2+(emb a)^3 =
      -(eta/s)+eta/(emb a)-eta/(emb a)^2+eta/(emb a)^3) : False := by
  let A := emb a
  have Aroot : A^n=1 := by simpa only [A,map_pow,map_one] using congrArg emb an
  obtain ⟨h,eight⟩ := lift_order emb inj red three (by decide : Nat.Coprime 3 8) n hn a an
    (residue_eight (red a) three redA)
  obtain ⟨e,divide,even,_,sr,four⟩ := separating_exponent (r:=(1:C)) h 1 eight
    (one_pow _) (show s^(2*3^1)=1 from six.pow_eq_one)
  have concl := four_terms hn en hz s A eta sn Aroot et divide even sr four equation
  rcases concl with square | equal | bad
  · exact square_impossible six h eight square
  · have phys : IsPrimitiveRoot ((emb a)^4) 6 := by simpa only [←equal,A] using six
    exact short_nonunit emb inj two a phys unit
  · exact (six.ne_one (by decide)) bad

end Erdos132.ThreePrimeTriangleEnd

#print axioms Erdos132.ThreePrimeTriangleEnd.collapsed_last_step
#print axioms Erdos132.ThreePrimeTriangleEnd.pure_last_step
