import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the registered weighted-divisor condition from any bounded first
denominator of a three-unit decomposition. -/
namespace SierpinskiEgyptianWeighted

def Weighted (p : ℕ) : Prop :=
  ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
    a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- Multiplying a first-branch witness scales both chosen divisors. In the
second branch just its unweighted divisor scales. -/
theorem scale {p c : ℕ} (hc : 0<c) (w : Weighted p) : Weighted (c*p) := by
  obtain ⟨x,lo,hi,a,b,da,db,h⟩ := w
  have low : c*p < 5*(c*x) := by
    calc c*p < c*(5*x) := Nat.mul_lt_mul_of_pos_left lo hc
         _ = _ := by ring
  have high : 5*(c*x) ≤ 3*(c*p) := by
    calc 5*(c*x) = c*(5*x) := by ring
         _ ≤ c*(3*p) := Nat.mul_le_mul_left _ hi
         _ = _ := by ring
  have offset : 5*(c*x)-c*p=c*(5*x-p) := by
    rw [Nat.mul_sub]
    congr 1
    ring
  refine ⟨c*x,low,high,?_⟩
  rcases h with first|second
  · refine ⟨c*a,c*b,Nat.mul_dvd_mul_left c da,Nat.mul_dvd_mul_left c db,Or.inl ?_⟩
    simpa only [offset,Nat.mul_add] using Nat.mul_dvd_mul_left c first
  · refine ⟨c*a,b,Nat.mul_dvd_mul_left c da,db.trans (dvd_mul_left x c),Or.inr ?_⟩
    simpa only [offset,Nat.mul_add,Nat.mul_assoc] using Nat.mul_dvd_mul_left c second

private theorem split_prime_factor {p x f u v : ℕ} (hp : p.Prime)
    (both : u*v∣p*x) (sum : f∣u+v) (div : p∣u) :
    ∃ a b : ℕ, a∣x ∧ b∣x ∧ (f∣a+b ∨ f∣a+p*b) := by
  obtain ⟨c,form⟩ := div
  have small : c*v∣x := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by
    simpa only [form,Nat.mul_assoc] using both)
  refine ⟨v,c,(dvd_mul_left v c).trans small,(dvd_mul_right c v).trans small,Or.inr ?_⟩
  simpa only [form,Nat.add_comm (p*c) v] using sum

theorem coprime_pair {p x f u v : ℕ} (hp : p.Prime) (both : u*v∣p*x)
    (sum : f∣u+v) : ∃ a b : ℕ, a∣x ∧ b∣x ∧ (f∣a+b ∨ f∣a+p*b) := by
  by_cases leftHit : p∣u
  · exact split_prime_factor hp both sum leftHit
  by_cases rightHit : p∣v
  · exact split_prime_factor hp (by simpa only [Nat.mul_comm v u] using both)
      (by simpa only [Nat.add_comm v u] using sum) rightHit
  have u0 : u.Coprime p := (hp.coprime_iff_not_dvd.mpr leftHit).symm
  have v0 : v.Coprime p := (hp.coprime_iff_not_dvd.mpr rightHit).symm
  exact ⟨u,v,u0.dvd_of_dvd_mul_left ((dvd_mul_right u v).trans both),
    v0.dvd_of_dvd_mul_left ((dvd_mul_left v u).trans both),Or.inl sum⟩

private theorem offset_coprime {p x : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xp : x<p) (lo : p<5*x) : (5*x-p).Coprime (p*x) := by
  let f := 5*x-p
  have total : p+f=5*x := by dsimp [f]; omega
  have px : p.Coprime x := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le_of_lt xp) (Nat.le_of_dvd hx h)
  have pf : p.Coprime f := hp.coprime_iff_not_dvd.mpr (by
    intro d
    have h : p∣5*x := by rw [←total]; exact Nat.dvd_add (dvd_refl p) d
    rcases hp.dvd_mul.mp h with h5|hx'
    · exact (Nat.not_le_of_lt p5) (Nat.le_of_dvd (by decide : 0<5) h5)
    · exact (hp.coprime_iff_not_dvd.mp px) hx')
  let g := x.gcd f
  have gx : g∣x := Nat.gcd_dvd_left _ _
  have gf : g∣f := Nat.gcd_dvd_right _ _
  have g5 : g∣5*x := gx.trans (dvd_mul_left x 5)
  have gp : g∣p := by
    have sub : 5*x-f=p := by dsimp [f]; omega
    simpa only [sub] using Nat.dvd_sub g5 gf
  have g1 : g∣1 := by rw [←px.gcd_eq_one]; exact Nat.dvd_gcd gp gx
  have xf : x.Coprime f := Nat.eq_one_of_dvd_one g1
  exact Nat.coprime_mul_iff_right.mpr ⟨pf.symm,xf.symm⟩

/-- Divide the last two denominators by their gcd. Their coprime product divides
p*x; their sum is a multiple of the offset. -/
theorem from_sorted_identity {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (xy : x≤y) (xz : x≤z)
    (identity : 5*x*y*z=p*(y*z+x*z+x*y)) : Weighted p := by
  have yz : 0<y*z := Nat.mul_pos hy hz
  have extra : 0<x*z+x*y := by positivity
  have lo : p<5*x := by
    by_contra! h
    have small := Nat.mul_le_mul_right (y*z) h
    have strict := Nat.mul_lt_mul_of_pos_left (show y*z<y*z+x*z+x*y by omega) hp.pos
    nlinarith only [small,strict,identity]
  have upper : y*z+x*z+x*y ≤ 3*(y*z) := by
    nlinarith only [Nat.mul_le_mul_right z xy,Nat.mul_le_mul_right y xz]
  have high : 5*x≤3*p := by
    by_contra! h
    have strict := Nat.mul_lt_mul_of_pos_right h yz
    have cap := Nat.mul_le_mul_left p upper
    nlinarith only [strict,cap,identity]
  let f := 5*x-p
  have total : 5*x=p+f := by dsimp [f]; omega
  have pre : f*(y*z)=p*x*(y+z) := by
    calc
      f*(y*z) = (p+f)*(y*z)-p*(y*z) := by rw [Nat.add_mul]; omega
      _ = (5*x*y*z)-p*(y*z) := by rw [←total]; congr 1; ring
      _ = p*x*(y+z) := by
        rw [identity]
        have eqn : p*(y*z+x*z+x*y)=p*(y*z)+p*x*(y+z) := by ring
        rw [eqn]
        omega
  obtain ⟨g,u,v,hg,cop,ey,ez⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  have reduced : f*g*(u*v)=p*x*(u+v) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*(f*g*(u*v)) = f*(y*z) := by rw [ey,ez]; ring
      _ = p*x*(y+z) := pre
      _ = g*(p*x*(u+v)) := by rw [ey,ez]; ring
  have us : u.Coprime (u+v) := Nat.coprime_self_add_right.mpr cop
  have vs : v.Coprime (u+v) := Nat.coprime_add_self_right.mpr cop.symm
  have unit : (u*v).Coprime (u+v) := Nat.coprime_mul_iff_left.mpr ⟨us,vs⟩
  have both : u*v∣p*x := unit.dvd_of_dvd_mul_right (by
    rw [←reduced]; exact dvd_mul_left (u*v) (f*g))
  have fp : f.Coprime (p*x) := offset_coprime hp p5 hx (by omega) lo
  have sum : f∣u+v := fp.dvd_of_dvd_mul_left (by
    rw [←reduced]; exact ⟨g*(u*v),by ring⟩)
  exact ⟨x,lo,high,coprime_pair hp both sum⟩

end SierpinskiEgyptianWeighted
