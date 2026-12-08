module
prelude
public import lemmas.SunPrimePowerOrbit
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int
import Init.Data.Int.OfNat
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.RCases

public section
namespace SunDeepPrimeOrbit

/-- After the initial step is already divisible by p², its p-th power
retains the leading coefficient modulo p without an oddness assumption. -/
private theorem one_step {q p A : Nat} (hq : p*p ∣ q) :
    ∃ w, (1+q*A)^p=1+(q*p)*(A+p*w) := by
  have exp (k : Nat) : ∃ v, (1+q*A)^k=1+q*(A*k)+q*q*v := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨v,e⟩ := ih
      refine ⟨v+A*k*A+q*v*A,?_⟩
      rw [Nat.pow_succ,e,Nat.mul_succ]
      grind only
  obtain ⟨v,e⟩ := exp p
  obtain ⟨s,eq⟩ := hq
  refine ⟨s*v,?_⟩
  rw [e,eq]
  grind only

theorem power_slope {p q A : Nat} (hq : p*p ∣ q) (d : Nat) :
    ∃ w, (1+q*A)^(p^d)=1+(q*p^d)*(A+p*w) := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨w,old⟩ := ih
    have div := Nat.dvd_trans hq (Nat.dvd_mul_right q (p^d))
    obtain ⟨v,ea⟩ := one_step (A:=A+p*w) div
    refine ⟨w+v,?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,old,ea,Nat.mul_add,Nat.mul_assoc q]
    grind only

/-- When p² divides q and gcd(p,x*A)=1, the orbit of x under 1+q*A
covers the full congruence class x modulo q at every higher p-power level.
This includes deeply ramified steps and also works for p=2. -/
theorem orbit {p q x A t : Nat} (pos : 0<p) (hq : p*p ∣ q)
    (unit : p.Coprime (x*A)) (same : x%q=t%q) (d : Nat) :
    ∃ k, k<p^d ∧ (x*(1+q*A)^k)%(q*p^d)=t%(q*p^d) := by
  have pd := Nat.dvd_trans (Nat.dvd_mul_right p p) hq
  have sam := congrArg (fun z : Nat => z%p) same
  simp only [Nat.mod_mod_of_dvd _ pd] at sam
  induction d with
  | zero => exact ⟨0,by simp,by simpa using same⟩
  | succ d ih =>
    obtain ⟨a,ha,first⟩ := ih
    obtain ⟨w,ep⟩ := power_slope (A:=A) hq d
    have dv := Nat.dvd_trans pd (Nat.dvd_mul_right q (p^d))
    have red := congrArg (fun z : Nat => z%p) first
    simp only [Nat.mod_mod_of_dvd _ dv] at red
    have slope : (A+p*w)%p=A%p := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _),Nat.add_zero,Nat.mod_mod]
    have combined : ((x*(1+q*A)^a)*(A+p*w))%p=(x*A)%p := by
      rw [Nat.mul_mod (x*_) _,Nat.mul_mod x A,red,←sam,slope]
    have u : p.Coprime (x*(1+q*A)^a*(A+p*w)) := by
      change p.gcd _=1
      rw [Nat.gcd_rec,combined,←Nat.gcd_rec]
      exact unit
    obtain ⟨b,hb,next⟩ := SunPrimeLift.lift_digit pos dv u first
    refine ⟨a+p^d*b,?_,?_⟩
    · have bound := Nat.mul_le_mul_left (p^d) (show b+1≤p by omega)
      rw [Nat.mul_succ] at bound
      rw [Nat.pow_succ]
      omega
    · rw [Nat.pow_add,Nat.pow_mul,ep,←Nat.mul_assoc,Nat.pow_succ p d,←Nat.mul_assoc q]
      exact next

/-- Exact orbit membership at a finite level. A discrepancy already
present modulo q persists for every exponent. -/
theorem orbit_iff {p q x A t : Nat} (pos : 0<p) (hq : p*p ∣ q)
    (unit : p.Coprime (x*A)) (d : Nat) :
    (∃ k, k<p^d ∧ (x*(1+q*A)^k)%(q*p^d)=t%(q*p^d)) ↔ x%q=t%q := by
  constructor
  · rintro ⟨k,_,hit⟩
    have hd := Nat.dvd_mul_right q (p^d)
    have eq := congrArg (fun z : Nat => z%q) hit
    simp only [Nat.mod_mod_of_dvd _ hd] at eq
    have one : (1+q*A)%q=1%q := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right q A),Nat.add_zero,Nat.mod_mod]
    have power : ((1+q*A)^k)%q=1%q := by
      rw [Nat.pow_mod (1+q*A),one,←Nat.pow_mod,Nat.one_pow]
    rw [Nat.mul_mod x _,power,←Nat.mul_mod,Nat.mul_one] at eq
    exact eq
  · exact fun h => orbit pos hq unit h d

end SunDeepPrimeOrbit
