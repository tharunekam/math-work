import FiveThickenedGenerators

namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- For a torsion integral ideal, every lift of its closed generator already
has p-th power equal to the principal generator times a factor which
reduces to one. The factor becomes a unit on every finite thickening. -/
theorem principal_power_factor {B D:Type*} [CommRing B] [CommRing D] [IsDomain D]
    (red:B→+*D) (I:Ideal B) (g h:B) (p:ℕ) (hin:h∈I) (hg:red g≠0)
    (eq:I^p=Ideal.span {g}) (re:(red h)^p=red g) :
    ∃u:B,h^p=g*u ∧ red u=1 := by
  have mem:=Ideal.pow_mem_pow hin p
  rw [eq,Ideal.mem_span_singleton] at mem
  obtain ⟨u,hu⟩:=mem
  have H:=congrArg red hu
  rw [map_pow,map_mul,re] at H
  exact ⟨u,hu,mul_left_cancel₀ hg (H.symm.trans (mul_one _).symm)⟩

/-- An explicit reciprocal-power Newton correction in any commutative
ring. Only the integer order needs to be a unit. -/
theorem inverse_power_step {B:Type*} [CommRing B] (e c:B) (m:ℕ) (hc:(m+1:B)*c=1) :
    ∃w:B,(1+e)*(1-e*c)^(m+1)=1+e^2*w := by
  obtain ⟨v,h⟩:=power_first_order (1:B) e (-c) m
  have eq:(1-e*c)^(m+1)=1-e+e^2*v:=by
    rw [show 1-e*c=1+e*(-c) by ring,h]
    simp only [one_pow,mul_one,mul_neg,hc,mul_one]
    ring
  exact ⟨v+e*v-1,by rw [eq]; ring⟩

def inverseRootApprox {B:Type*} [CommRing B] (u c:B) (p:ℕ) : ℕ→B
  | 0=>1
  | n+1=>let t:=inverseRootApprox u c p n
         t*(1-(u*t^p-1)*c)

/-- The same sequence simultaneously supplies the roots at every finite
thickening and their compatibility, without appealing to a completed
meromorphic function field. -/
theorem inverse_root_approximations {B:Type*} [CommRing B] (π u c:B) (m:ℕ)
    (hu:π∣u-1) (hc:(m+1:B)*c=1) (n:ℕ) :
    let s:=inverseRootApprox u c (m+1)
    π^(n+1)∣u*(s n)^(m+1)-1 ∧ π^(n+1)∣s (n+1)-s n := by
  let s:=inverseRootApprox u c (m+1)
  have err (j:ℕ) : π^(j+1)∣u*(s j)^(m+1)-1 := by
    induction j with
    | zero=>simpa [s,inverseRootApprox] using hu
    | succ j ih=>
      let e:=u*(s j)^(m+1)-1
      obtain ⟨b,hb⟩:=ih
      obtain ⟨w,hw⟩:=inverse_power_step e c m hc
      have split:u*(s j)^(m+1)=1+e:=by dsimp [e]; ring
      have H:u*(s (j+1))^(m+1)-1=e^2*w:=by
        change u*(s j*(1-e*c))^(m+1)-1=_
        rw [mul_pow,←mul_assoc,split,hw]
        ring
      refine ⟨π^j*b^2*w,?_⟩
      rw [H,show e=π^(j+1)*b from hb,pow_succ π j.succ,pow_succ π j]
      ring
  refine ⟨err n,?_⟩
  obtain ⟨b,hb⟩:=err n
  refine ⟨-(s n*b*c),?_⟩
  change s n*(1-(u*(s n)^(m+1)-1)*c)-s n=_
  rw [hb]
  ring

/-- A torsion numerator has compatible algebraic polynomial p-th roots
modulo all π-powers after the principal factor is normalized. -/
theorem compatible_torsion_root {B:Type*} [CommRing B] (π u c h g:B) (m:ℕ)
    (hh:h^(m+1)=g*u) (hu:π∣u-1) (hc:(m+1:B)*c=1) :
    ∃s:ℕ→B,s 0=h ∧ ∀n,π^(n+1)∣(s n)^(m+1)-g ∧ π^(n+1)∣s (n+1)-s n := by
  let t:=inverseRootApprox u c (m+1)
  refine ⟨fun n=>h*t n,by simp [t,inverseRootApprox],?_⟩
  intro n
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=inverse_root_approximations π u c m hu hc n
  constructor
  · refine ⟨g*a,?_⟩
    change (h*t n)^(m+1)-g=_
    rw [mul_pow,hh]
    linear_combination g*ha
  · refine ⟨h*b,?_⟩
    change h*t (n+1)-h*t n=_
    linear_combination h*hb

#print axioms principal_power_factor
#print axioms inverse_power_step
#print axioms inverse_root_approximations
#print axioms compatible_torsion_root
end
end BealCM.FiveFibre.FormalPicard
