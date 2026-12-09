module
prelude
public import UniversalValuationSeedLift
public import CofactorReciprocity
public import PrimeSeedCovering
public import CofactorEndpointCore
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
namespace Uniform53

/-- A prime seed with successor divisible by nine excludes its complete exponent residue. -/
theorem excludes_class {k d q : Nat} (hq : q.Prime)
    (shape : q=2^(k+1)*d+1) (r53 : q%53=2) (nine : 9∣q+1)
    {n : Nat} (hu : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) :
    n.factorization 53 % (2*(2^k*d)) ≠ 2^k*d := by
  obtain ⟨hp,_,square⟩ := (unique 53).mpr rfl
  have bn : 53∣n := (show 53∣53^2 by decide).trans square
  have q2 : q≠2 := by
    intro eq
    have impossible : 9∣2+1 := by
      simpa only [eq] using nine
    exact (by decide : ¬ 9∣2+1) impossible
  have q53 : q≠53 := by
    intro eq
    have impossible : 53%53=2 := by
      simpa only [eq] using r53
    exact (by decide : 53%53≠2) impossible
  exact CofactorCanonicalR1.forbidden_seed_level hp bn hq q2 q53 nine
    (Level18Uniform.reciprocity_seed hq shape r53) hu unique

private def validNumber (n : Nat) : Prop := Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53)

private theorem invalid_residue (k d q : Nat) (hq : q.Prime)
    (shape : q=2^(k+1)*d+1) (r53 : q%53=2) (nine : 9∣q+1)
    (n : Nat) (hn : validNumber n) :
    n.factorization 53 % (2*(2^k*d)) ≠ 2^k*d :=
  excludes_class hq shape r53 nine hn.1 hn.2

/-- Every modulus and lower bound admit an odd cofactor whose odd multiples are
excluded from the dyadic level of the exponent of the repeated prime 53. -/
theorem exists_coprime_obstruction (k M B : Nat) (hM : 0<M) :
    ∃ d : Nat, B<d ∧ Odd d ∧ d.Coprime M ∧
      ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) →
        ∀ u : Nat, Odd u → n.factorization 53 ≠ 2^k*d*u := by
  obtain ⟨d,big,odd,cop,exc⟩ := CofactorEndpointCore.obstruction (P:=Nat.Prime)
    validNumber (fun n => n.factorization 53) exists_seed_progression invalid_residue k M B hM
  exact ⟨d,big,odd,cop,fun n hu uniq => exc n ⟨hu,uniq⟩⟩

/-- At every level, every positive-step progression of odd cofactors has arbitrarily
late blocks of arbitrary finite length excluded from the repeated-prime exponent. -/
theorem arbitrary_progression_gaps (k a s length B : Nat) (hs : 0<s)
    (h2 : 2∣s) (ha : Odd a) :
    ∃ j : Nat, B<j ∧ ∀ i<length, ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) →
      n.factorization 53 ≠ 2^k*(a+s*(j+i)) := by
  have odd : a%2=1 := by obtain ⟨h,eq⟩ := ha; omega
  obtain ⟨j,big,exc⟩ := CofactorEndpointCore.gaps (P:=Nat.Prime) validNumber
    (fun n => n.factorization 53) arbitrary_prime_seed_blocks invalid_residue k a s length B hs h2 odd
  exact ⟨j,big,fun i hi n hu uniq => exc i hi n ⟨hu,uniq⟩⟩

end Uniform53
