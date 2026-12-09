module
prelude
public import CofactorReciprocity
public import PrimeSeedCovering
public import PrimeSeedAffine
public import Init.RCases

@[expose] public section
namespace Uniform53

/-- Every positive avoided modulus and every lower bound admit an odd cofactor whose
companion prime is an actual divisor of the shifted power of 53. -/
theorem exists_coprime_prime_divisor_seed (k M B : Nat) (hM : 0 < M) :
    ∃ d q : Nat, B < d ∧ (∃ t : Nat, d=2*t+1) ∧ d.Coprime M ∧ Nat.Prime q ∧
      q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1 ∧ q ∣ 53^(2^k*d)+1 := by
  obtain ⟨d,q,db,od,cm,pr,shape,r,nine⟩ := exists_seed_progression k M B hM
  exact ⟨d,q,db,od,cm,pr,shape,r,nine,Level18Uniform.reciprocity_seed pr shape r⟩

/-- Arbitrarily late blocks of any positive-step progression have a large odd seed
at every position, each witnessed by a prime divisor of the corresponding shifted power. -/
theorem arbitrary_prime_divisor_blocks (k a s length B D : Nat) (hs : 0<s) :
    ∃ j, B<j ∧ ∀ i : Nat, i<length → ∃ d q : Nat,
      D<d ∧ (∃ t : Nat, d=2*t+1) ∧ Nat.Prime q ∧ q=2^(k+1)*d+1 ∧
      q%53=2 ∧ 9∣q+1 ∧ d∣a+s*(j+i) ∧ q∣53^(2^k*d)+1 := by
  obtain ⟨j,hj,all⟩ := arbitrary_prime_seed_blocks k a s length B D hs
  refine ⟨j,hj,?_⟩
  intro i hi
  obtain ⟨d,q,db,od,pr,shape,r,nine,dvd⟩ := all i hi
  exact ⟨d,q,db,od,pr,shape,r,nine,dvd,Level18Uniform.reciprocity_seed pr shape r⟩

/-- A single residue class of indices supplies divisor witnesses simultaneously to
all members of a finite list of affine forms, allowing different levels and bounds. -/
theorem simultaneous_affine_prime_divisors (level bound : Nat → Nat)
    (forms : List CofactorAffine.Form) : ∃ R C : Nat, 0<C ∧ ∀ i f, f∈forms →
      ∃ d q : Nat, bound f.family<d ∧ d∣f.offset+f.slope*(R+C*i) ∧
      (∃ u : Nat, d=2*u+1) ∧ Nat.Prime q ∧ q=2^(level f.family+1)*d+1 ∧
      q%53=2 ∧ 9∣q+1 ∧ q∣53^(2^(level f.family)*d)+1 := by
  obtain ⟨R,C,pos,all⟩ := simultaneous_prime_seeds level bound forms
  refine ⟨R,C,pos,?_⟩
  intro i f mem
  obtain ⟨d,q,db,dvd,od,pr,shape,r,nine⟩ := all i f mem
  exact ⟨d,q,db,dvd,od,pr,shape,r,nine,Level18Uniform.reciprocity_seed pr shape r⟩

end Uniform53
