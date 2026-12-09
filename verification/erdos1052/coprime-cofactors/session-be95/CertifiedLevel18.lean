module
prelude
public import CertifiedLevel18Core
public import CofactorDirichlet

public section
namespace Uniform53Certified

/-- Arbitrarily large odd cofactors coprime to every old level-18 cofactor
produce primes in the simultaneous residue classes needed by the repeated-53 argument. -/
theorem fresh_level18_seed (B : Nat) :
    ∃ d q : Nat, B<d ∧ d%2=1 ∧ (∀ c ∈ catalogCofactors, d.Coprime c) ∧
      Nat.Prime q ∧ q=524288*d+1 ∧ q%53=2 ∧ 9 ∣ q+1 :=
  level18_core (P := Nat.Prime) (fun n {_ _} h u => CofactorDirichlet.prime_gt n h u) B
end Uniform53Certified
