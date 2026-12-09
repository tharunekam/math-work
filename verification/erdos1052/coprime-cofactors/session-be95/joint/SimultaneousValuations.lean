module
prelude
public import CanonicalUniformNamed
public import CanonicalBinaryEndpoints
public import PrimeSeedAffine
public import CofactorResidueLift

@[expose] public section
namespace Uniform53

/-- The same residue class of indices excludes the exponents of both 2 and 53
for all odd values of every member of a prescribed finite family of affine forms. -/
theorem simultaneous_two_and_fifty_three (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f∈forms →
      let z := f.offset+f.slope*(R+C*i)
      (∃ a : Nat, z=2*a+1) → ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
        (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=53) →
        (padicValNat 2 n ≠ 2*z ∧ CanonicalFactor.exponent n 53 ≠ 2*z) := by
  obtain ⟨R,C,pos,all⟩ := simultaneous_prime_seeds (fun _ => 1) (fun _ => 0) forms
  refine ⟨R,C,pos,?_⟩
  intro i f mem z odd n hu unique
  obtain ⟨d,q,positive,div,od,prime,shape,r53,nine⟩ := all i f mem
  have h2 : padicValNat 2 n ≠ 2*z := fun same =>
    BinaryCofactor53.forbidden_binary_divisor prime shape
      (CanonicalUniformArithmetic.q_fifty_three r53) nine od odd hu unique same div
  have residue : (2*z)%(2*(2*d))=2*d := CofactorResidueLift.odd_multiple
    (by decide : 0<2) positive (CanonicalUniformArithmetic.odd_mod odd) div
  have h53 := Uniform53.excludes_class (k:=1) prime shape r53 nine hu unique
  exact ⟨h2,fun same => h53 ((congrArg (fun v : Nat => v%(2*(2*d))) same).trans residue)⟩

end Uniform53
