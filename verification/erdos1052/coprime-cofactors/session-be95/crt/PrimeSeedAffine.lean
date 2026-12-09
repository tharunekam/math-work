module
prelude
public import CofactorProgression
public import CofactorAffine

@[expose] public section
namespace Uniform53
set_option linter.constructorNameAsVariable false
/-- A cofactor above the requested bound divides the given value, and its associated
prime meets the dyadic, modulus-53 and modulus-9 seed constraints. -/
def HasSeedFor (P : Nat → Prop) (k bound z : Nat) : Prop :=
  ∃ d q : Nat, bound < d ∧ d∣z ∧ (∃ u : Nat, d=2*u+1) ∧ P q ∧
    q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1

/-- One residue class of indices works for all members of a finite collection, each
at its own dyadic level, with its own lower bound, affine offset, and positive slope. -/
private theorem simultaneous_seeds {P : Nat → Prop}
    (source : ∀ k M B : Nat, 0<M → ∃ d q : Nat, B<d ∧ (∃ t : Nat, d=2*t+1) ∧ d.Coprime M ∧ P q ∧ q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1) (level bound : Nat → Nat) (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f ∈ forms →
      HasSeedFor P (level f.family) (bound f.family) (f.offset+f.slope*(R+C*i)) := by
  refine CofactorAffine.simultaneous (fun k => HasSeedFor P (level k) (bound k)) ?_ forms
  intro k M hM
  obtain ⟨d,q,db,odd,unit,qp,shape,r53,nine⟩ := source (level k) M (bound k) hM
  exact ⟨d, Nat.lt_of_le_of_lt (Nat.zero_le _) db, unit, fun z hz => ⟨d,q,db,hz,odd,qp,shape,r53,nine⟩⟩
/-- All affine forms admit arbitrarily large cofactor seeds at their own dyadic levels. -/
theorem simultaneous_prime_seeds (level bound : Nat → Nat) (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f ∈ forms →
      HasSeedFor Nat.Prime (level f.family) (bound f.family) (f.offset+f.slope*(R+C*i)) :=
  simultaneous_seeds (P := Nat.Prime) exists_seed_progression level bound forms
end Uniform53
