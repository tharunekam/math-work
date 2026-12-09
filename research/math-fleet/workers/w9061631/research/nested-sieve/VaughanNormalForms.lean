import VaughanWeighted
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! The two registered weighted branches have exact arithmetic normal forms
at prime inputs. The second form records the necessary bound on its offset. -/
namespace SierpinskiNormalForms

def branch (p L : ℕ) : Prop :=
  ∃ x a b : ℕ, p<5*x ∧ 5*x≤3*p ∧ a∣x ∧ b∣x ∧ (5*x-p)∣a+L*b

def vaughan (p : ℕ) : Prop :=
  ∃ r s t : ℕ, 0<r ∧ 0<s ∧ 0<t ∧ 5*r*s*t-1 ∣ r*p+s

def typeI (p : ℕ) : Prop :=
  ∃ A D F : ℕ, 0<A ∧ 0<D ∧ 0<F ∧ F≤2*p ∧ F∣5*A^2*D+1 ∧ 5*A*D∣p+F

/-- Cancelling a common factor of the two selected divisors preserves their
weighted divisibility when the input and first denominator are coprime. -/
theorem normalize_divisors {p x a b L : ℕ} (hx : 0<x) (lower : p<5*x)
    (cop : x.Coprime p) (da : a∣x) (db : b∣x) (dw : 5*x-p∣a+L*b) :
    ∃ u v t : ℕ, 0<u ∧ 0<v ∧ 0<t ∧ u.Coprime v ∧ x=u*t*v ∧ 5*x-p∣u+L*v := by
  let f := 5*x-p
  have gx : x.gcd f ∣ x := Nat.gcd_dvd_left _ _
  have gf : x.gcd f ∣ f := Nat.gcd_dvd_right _ _
  have g5 : x.gcd f ∣ 5*x := gx.trans ⟨5,by ring⟩
  have gp : x.gcd f ∣ p := by
    have diff : 5*x-f=p := by dsimp [f]; omega
    simpa only [diff] using Nat.dvd_sub g5 gf
  have one : x.gcd f ∣ 1 := by
    rw [←cop.gcd_eq_one]
    exact Nat.dvd_gcd gx gp
  have copxf : x.Coprime f := Nat.eq_one_of_dvd_one one
  obtain ⟨g,u,v,hg,uv,ea,eb⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left b (Nat.pos_of_dvd_of_pos da hx))
  have gd : g∣x := (show g∣a from ⟨u,by rw [ea]; ring⟩).trans da
  obtain ⟨y,ey⟩ := gd
  have du : u∣y := (Nat.mul_dvd_mul_iff_left hg).mp (by
    simpa only [ea,ey,Nat.mul_comm u g] using da)
  have dv : v∣y := (Nat.mul_dvd_mul_iff_left hg).mp (by
    simpa only [eb,ey,Nat.mul_comm v g] using db)
  obtain ⟨t,et⟩ := uv.mul_dvd_of_dvd_of_dvd du dv
  have ex : x=u*(g*t)*v := by rw [ey,et]; ring
  have hu : 0<u := Nat.pos_of_dvd_of_pos ⟨g*t*v,by rw [ex]; ring⟩ hx
  have hv : 0<v := Nat.pos_of_dvd_of_pos ⟨u*(g*t),by rw [ex]; ring⟩ hx
  have ht : 0<g*t := Nat.pos_of_dvd_of_pos ⟨u*v,by rw [ex]; ring⟩ hx
  have gc : f.Coprime g := Nat.Coprime.coprime_dvd_right ⟨y,ey⟩ copxf.symm
  have scaled : f∣g*(u+L*v) := by
    have eqn : a+L*b=g*(u+L*v) := by rw [ea,eb]; ring
    simpa only [←eqn] using dw
  exact ⟨u,v,g*t,hu,hv,ht,uv,ex,gc.dvd_of_dvd_mul_left scaled⟩

private theorem prime_coprime {p x : ℕ} (hp : p.Prime) (hx : 0<x) (xp : x<p) :
    x.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt xp) (Nat.le_of_dvd hx h))).symm

/-- The first branch forces a Vaughan congruence. The original first
denominator is exactly s*t*k and the reduced divisors are coprime. -/
theorem first_primitive {p x a b : ℕ} (cop : x.Coprime p) (low : p<5*x) (da : a∣x) (db : b∣x) (div : 5*x-p∣a+b) :
    ∃ r s t k : ℕ, 0<r ∧ 0<s ∧ 0<t ∧ 0<k ∧ s.Coprime k ∧
      x=s*t*k ∧ (5*r*s*t-1)*k=r*p+s := by
  have hx : 0<x := by omega
  obtain ⟨s,k,t,hs,hk,ht,hsk,shape,h⟩ := normalize_divisors hx low cop
    da db (L:=1) (by simpa only [Nat.one_mul] using div)
  have fit : 5*x-p∣s+k := by simpa only [Nat.one_mul] using h
  obtain ⟨r,er⟩ := fit
  have hr : 0<r := Nat.pos_of_dvd_of_pos ⟨5*x-p,by rw [er]; ring⟩ (by omega : 0<s+k)
  have add : 5*x=p+(5*x-p) := by omega
  have idn : 5*r*s*t*k=r*p+(s+k) := calc
    5*r*s*t*k = r*(5*x) := by rw [shape]; ring
    _ = r*(p+(5*x-p)) := congrArg (fun z : ℕ => r*z) add
    _ = r*p+(s+k) := by rw [er]; ring
  have pos : 0<5*r*s*t := by positivity
  have succ : (5*r*s*t-1)+1=5*r*s*t := by omega
  have d := congrArg (fun z : ℕ => z*k) succ
  change ((5*r*s*t-1)+1)*k=5*r*s*t*k at d
  rw [Nat.add_mul,Nat.one_mul] at d
  exact ⟨r,s,t,k,hr,hs,ht,hk,hsk,shape,by omega⟩

theorem first_normalized {p : ℕ} (hp : p.Prime) {x a b : ℕ} (low : p<5*x)
    (high : 5*x≤3*p) (da : a∣x) (db : b∣x) (div : 5*x-p∣a+b) :
    ∃ r s t k : ℕ, 0<r ∧ 0<s ∧ 0<t ∧ 0<k ∧ s.Coprime k ∧
      x=s*t*k ∧ (5*r*s*t-1)*k=r*p+s :=
  first_primitive (prime_coprime hp (by omega) (by omega)) low da db div

/-- The second branch forces the Type-I congruences with the same x and
F = 5x-p. The original upper bound gives F ≤ 2p. -/
theorem second_primitive {p x a b : ℕ} (cop : x.Coprime p) (low : p<5*x) (high : 5*x≤3*p) (da : a∣x) (db : b∣x)
    (div : 5*x-p∣a+p*b) :
    ∃ A D F u : ℕ, 0<A ∧ 0<D ∧ 0<F ∧ 0<u ∧ F≤2*p ∧ F=5*x-p ∧
      x=A*D*u ∧ p+F=5*A*D*u ∧ F∣5*A^2*D+1 := by
  have hx : 0<x := by omega
  obtain ⟨u,A,D,hu,hA,hD,_,shape,hit⟩ := normalize_divisors hx low
    cop da db div
  let F := 5*x-p
  have add : p+F=5*x := by dsimp [F]; omega
  have step : p+F=5*A*D*u := by rw [add,shape]; ring
  have dux : u∣x := ⟨D*A,by rw [shape]; ring⟩
  have ucp : u.Coprime p := Nat.Coprime.coprime_dvd_left dux cop
  let g := F.gcd p
  have gf : g∣F := Nat.gcd_dvd_left _ _
  have gp : g∣p := Nat.gcd_dvd_right _ _
  have gsum : g∣u+p*A := gf.trans hit
  have gu : g∣u := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left gp A)).mpr gsum
  have g1 : g∣1 := by rw [←ucp.gcd_eq_one]; exact Nat.dvd_gcd gu gp
  have fp : F.Coprime p := Nat.eq_one_of_dvd_one g1
  obtain ⟨w,ew⟩ := hit
  change u+p*A=F*w at ew
  have rhs : F∣p*(5*A^2*D+1)+F := by
    refine ⟨5*A*D*w,?_⟩
    calc
      p*(5*A^2*D+1)+F = (5*A*D)*(u+p*A) := by nlinarith only [step]
      _ = F*(5*A*D*w) := by rw [ew]; ring
  have prod : F∣p*(5*A^2*D+1) := (Nat.dvd_add_iff_left (dvd_refl F)).mpr rhs
  exact ⟨A,D,F,u,hA,hD,by dsimp [F]; omega,hu,by dsimp [F]; omega,rfl,
    by rw [shape]; ring,step,fp.dvd_of_dvd_mul_left prod⟩

theorem second_normalized {p : ℕ} (hp : p.Prime) {x a b : ℕ}
    (low : p<5*x) (high : 5*x≤3*p) (da : a∣x) (db : b∣x) (div : 5*x-p∣a+p*b) :
    ∃ A D F u : ℕ, 0<A ∧ 0<D ∧ 0<F ∧ 0<u ∧ F≤2*p ∧ F=5*x-p ∧
      x=A*D*u ∧ p+F=5*A*D*u ∧ F∣5*A^2*D+1 :=
  second_primitive (prime_coprime hp (by omega) (by omega)) low high da db div

theorem first_to_vaughan {p : ℕ} (hp : p.Prime) (H : branch p 1) : vaughan p := by
  obtain ⟨x,a,b,low,high,da,db,hit⟩ := H
  have h : 5*x-p∣a+b := by simpa only [Nat.one_mul] using hit
  obtain ⟨r,s,t,k,hr,hs,ht,_,_,_,er⟩ := first_normalized hp low high da db h
  exact ⟨r,s,t,hr,hs,ht,k,er.symm⟩

theorem second_to_typeI {p : ℕ} (hp : p.Prime) (H : branch p p) :
    typeI p := by
  obtain ⟨x,a,b,low,high,da,db,hit⟩ := H
  obtain ⟨A,D,F,u,hA,hD,hF,_,cap,_,_,step,fac⟩ := second_normalized hp low high da db hit
  exact ⟨A,D,F,hA,hD,hF,cap,fac,u,step⟩

theorem typeI_to_second {p : ℕ} (H : typeI p) : branch p p := by
  obtain ⟨A,D,F,_,_,hF,cap,fac,u,step⟩ := H
  let x := A*D*u
  have eqn : p+F=5*x := by dsimp [x]; rw [step]; ring
  have low : p<5*x := by omega
  have high : 5*x≤3*p := by omega
  have delta : 5*x-p=F := by omega
  have mult : F∣u+p*A+F*A := by
    have fr : u+p*A+F*A=(5*A^2*D+1)*u := by
      calc
        u+p*A+F*A = u+(p+F)*A := by ring
        _ = _ := by rw [step]; ring
    rw [fr]
    exact dvd_mul_of_dvd_left fac u
  have hit : F∣u+p*A := (Nat.dvd_add_iff_left (dvd_mul_right F A)).mpr mult
  refine ⟨x,u,A,low,high,⟨A*D,by dsimp [x]; ring⟩,
    ⟨D*u,by dsimp [x]; ring⟩,?_⟩
  simpa only [delta] using hit

theorem second_iff_typeI {p : ℕ} (hp : p.Prime) :
    branch p p ↔ typeI p := ⟨second_to_typeI hp,typeI_to_second⟩

theorem vaughan_to_first {p : ℕ} (H : vaughan p) : branch p 1 := by
  obtain ⟨r,s,t,hr,hs,ht,k,ev⟩ := H
  have hk : 0<k := by
    by_contra! zero
    have z : k=0 := by omega
    rw [z,Nat.mul_zero] at ev
    omega
  have pos : 0<5*r*s*t := by positivity
  have restore : 5*r*s*t=(5*r*s*t-1)+1 := by omega
  have idn : 5*r*s*t*k=r*p+s+k := by
    calc
      5*r*s*t*k = ((5*r*s*t-1)+1)*k := congrArg (fun z : ℕ => z*k) restore
      _ = (5*r*s*t-1)*k+k := by ring
      _ = _ := by rw [←ev]
  obtain ⟨lo,hi,sa,kb,hit⟩ := SierpinskiVaughan.explicit_weight hr hs ht hk idn
  exact ⟨s*t*k,s,k,lo,by omega,sa,kb,by simpa only [Nat.one_mul] using hit⟩

theorem first_iff_vaughan {p : ℕ} (hp : p.Prime) : branch p 1 ↔ vaughan p :=
  ⟨first_to_vaughan hp,vaughan_to_first⟩

theorem weighted_iff_normal_forms {p : ℕ} (hp : p.Prime) :
    SierpinskiVaughan.weighted p ↔ vaughan p ∨ typeI p := by
  constructor
  · rintro ⟨x,lo,hi,a,b,da,db,h | h⟩
    · exact Or.inl ((first_iff_vaughan hp).mp
        ⟨x,a,b,lo,hi,da,db,by simpa only [Nat.one_mul] using h⟩)
    · exact Or.inr ((second_iff_typeI hp).mp ⟨x,a,b,lo,hi,da,db,h⟩)
  · rintro (h | h)
    · obtain ⟨x,a,b,lo,hi,da,db,h⟩ := vaughan_to_first h
      exact ⟨x,lo,hi,a,b,da,db,Or.inl (by simpa only [Nat.one_mul] using h)⟩
    · obtain ⟨x,a,b,lo,hi,da,db,h⟩ := typeI_to_second h
      exact ⟨x,lo,hi,a,b,da,db,Or.inr h⟩

end SierpinskiNormalForms
