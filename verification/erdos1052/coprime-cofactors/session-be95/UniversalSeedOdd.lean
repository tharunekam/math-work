module
prelude
public import UniversalSeedCore

@[expose] public section
namespace Uniform53Core

/-- Expose oddness by the same existential equation as `Odd` on naturals. -/
theorem seed_odd {P : Nat → Prop} (crt : CRT) (primes : PrimeProgressions P)
    (k M B : Nat) (hM : 0 < M) :
    ∃ d q : Nat, B < d ∧ (∃ t : Nat, d = 2*t+1) ∧ d.Coprime M ∧ P q ∧
      q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1 := by
  obtain ⟨d,q,db,odd,cp,pr,form,res,nine⟩ := seed_core crt primes k M B hM
  exact ⟨d,q,db,⟨d/2,by omega⟩,cp,pr,form,res,nine⟩

end Uniform53Core
