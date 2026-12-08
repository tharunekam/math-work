module
prelude
public import lemmas.SunPrimeLift
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int
import Init.Data.Int.OfNat
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.RCases
import Init.ByCases

public section
namespace SunPrimePowerOrbit

private theorem expansion (q A k : Nat) :
    ∃ w : Nat, (1+q*A)^k=1+q*(A*k)+q*q*w := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,e⟩ := ih
    refine ⟨w + A*k*A + q*w*A,?_⟩
    rw [Nat.pow_succ,e,Nat.mul_succ]
    grind

/-- At every base-p level, the p-th powering step retains the initial
unit slope modulo p. -/
theorem power_slope (p A d : Nat) (odd : p%2=1) :
    ∃ w, (1+p*A)^(p^d)=1+p^(d+1)*(A+p*w) := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    cases d with
    | zero =>
      obtain ⟨w,e⟩ := SunPrimeLift.odd_power p A odd
      exact ⟨w,by simpa [Nat.pow_succ] using e⟩
    | succ j =>
      obtain ⟨w,old⟩ := ih
      let q := p^(j+2)
      have rep : q=p^j*p*p := by dsimp [q]; rw [Nat.pow_succ,Nat.pow_succ]
      obtain ⟨v,e⟩ := expansion q (A+p*w) p
      refine ⟨w+p^j*v,?_⟩
      calc
        (1+p*A)^(p^(j+1+1)) = ((1+p*A)^(p^(j+1)))^p := by rw [←Nat.pow_mul,Nat.pow_succ p (j+1)]
        _ = (1+q*(A+p*w))^p := by rw [old]
        _ = _ := by
          rw [e,show p^(j+1+1+1)=q*p by rw [Nat.pow_succ],rep]
          grind only

/-- For every d, the first p^d exponents reach every class modulo p^(d+1)
compatible with the initial unit modulo p. -/
theorem orbit {p x A t : Nat} (odd : p%2=1) (unit : p.Coprime (x*A))
    (same : x%p=t%p) (d : Nat) :
    ∃ k, k<p^d ∧ (x*(1+p*A)^k)%(p^(d+1))=t%(p^(d+1)) := by
  have pos : 0<p := by omega
  induction d with
  | zero => exact ⟨0,by simp,by simpa using same⟩
  | succ d ih =>
    obtain ⟨a,ha,first⟩ := ih
    obtain ⟨w,ep⟩ := power_slope p A d odd
    have dv : p ∣ p^(d+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
    have red := congrArg (fun z : Nat => z%p) first
    simp only [Nat.mod_mod_of_dvd _ dv] at red
    have slope : (A+p*w)%p=A%p := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _),Nat.add_zero,Nat.mod_mod]
    have combined : ((x*(1+p*A)^a)*(A+p*w))%p=(x*A)%p := by
      rw [Nat.mul_mod (x*_) _,Nat.mul_mod x A,red,←same,slope]
    have u : p.Coprime (x*(1+p*A)^a*(A+p*w)) := by
      change p.gcd _=1
      rw [Nat.gcd_rec,combined,←Nat.gcd_rec]
      exact unit
    obtain ⟨b,hb,next⟩ := SunPrimeLift.lift_digit pos dv u first
    refine ⟨a+p^d*b,?_,?_⟩
    · have bound := Nat.mul_le_mul_left (p^d) (show b+1≤p by omega)
      rw [Nat.mul_succ] at bound
      rw [Nat.pow_succ]
      omega
    · rw [Nat.pow_add,Nat.pow_mul,ep,←Nat.mul_assoc,Nat.pow_succ p (d+1)]
      exact next

end SunPrimePowerOrbit
