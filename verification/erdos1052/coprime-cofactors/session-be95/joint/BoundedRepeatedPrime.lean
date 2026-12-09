module
prelude
public import Registered2657Binary
public import BaseTwoSeed
public import PrimeSeedAffine
public import CanonicalUniformArithmetic
public import BinarySeedSize
public import Init.RCases

@[expose] public section
namespace UniformBinary

/-- A common residue class works for every prescribed affine form and every
possible exceptional prime up to a fixed bound, other than three. An odd
multiple of any resulting form value cannot be the half binary valuation. -/
theorem simultaneous_bounded_repeated_prime (Z : Nat) (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f∈forms → ∀ m : Nat,
      f.offset+f.slope*(R+C*i) ∣ m → m%2=1 → ∀ n z : Nat, z≤Z → 3≠z →
      Erdos1052.IsUnitaryPerfect n →
      (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z) →
      padicValNat 2 n ≠ 2*m := by
  obtain ⟨R,C,positive,all⟩ :=
    Uniform53.simultaneous_prime_seeds (fun _ => 1) (fun _ => Z) forms
  refine ⟨R,C,positive,?_⟩
  intro i f mem m multiple odd n z small three hu unique eqn
  obtain ⟨d,q,large,div,od,prime,shape,_,nine⟩ := all i f mem
  have shape4 : q=4*d+1 := shape
  have qz : q≠z := q_ne_of_large shape4 large small
  exact Registered2657Binary.forbidden_from_binary_seed prime
    (CanonicalUniformArithmetic.q_two nine) qz three nine
    (BinaryCofactor53.quadratic_character_binary_seed prime shape4 od)
    odd hu unique eqn (Nat.dvd_trans div multiple)
end UniformBinary
