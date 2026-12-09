module
prelude
public import PrimeDivisorSeeds
public import OddShiftLift
public import Init.RCases

@[expose] public section
namespace Uniform53

/-- A common arithmetic progression supplies an actual prime divisor of the
full shifted power at every odd value of each prescribed affine form. -/
theorem simultaneous_affine_shifted_prime_divisors (level bound : Nat → Nat)
    (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f∈forms →
      (f.offset+f.slope*(R+C*i))%2=1 →
      ∃ d q : Nat, bound f.family<d ∧ d∣f.offset+f.slope*(R+C*i) ∧
        (∃ u : Nat, d=2*u+1) ∧ Nat.Prime q ∧ q=2^(level f.family+1)*d+1 ∧
        q%53=2 ∧ 9∣q+1 ∧ q∣53^(2^(level f.family)*d)+1 ∧
        q∣53^(2^(level f.family)*(f.offset+f.slope*(R+C*i)))+1 := by
  obtain ⟨R,C,pos,witness⟩ := simultaneous_affine_prime_divisors level bound forms
  refine ⟨R,C,pos,?_⟩
  intro i f mem odd
  obtain ⟨d,q,large,div,od,prime,shape,r53,nine,seed⟩ := witness i f mem
  exact ⟨d,q,large,div,od,prime,shape,r53,nine,seed,CofactorQR.lift_odd odd div seed⟩

end Uniform53
