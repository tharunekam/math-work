module
prelude
public import UniversalSeedOdd
public import CofactorCRT
public import CofactorDirichlet

@[expose] public section
namespace Uniform53

/-- Unbounded odd seed divisors in every dyadic level and coprime to every positive M. -/
theorem exists_seed_progression (k M B : Nat) (hM : 0 < M) :
    ∃ d q : Nat, B < d ∧ (∃ t : Nat, d = 2*t+1) ∧ d.Coprime M ∧ Nat.Prime q ∧
      q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1 :=
  Uniform53Core.seed_odd (P := Nat.Prime) CofactorCRT.solve
    (fun n {_ _} h u => CofactorDirichlet.prime_gt n h u) k M B hM

end Uniform53
