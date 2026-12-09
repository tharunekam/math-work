module
prelude
public import CofactorResidueLift
public import Init.Data.Int.Pow

@[expose] public section
namespace CofactorEndpointCore

/-- Convert a canonical exclusion of a single prime-seed residue into a uniform
exclusion for each odd multiple. The seed and canonical transfer are explicit. -/
theorem obstruction {P : Nat → Prop} (realizes : Nat → Prop) (valuation : Nat → Nat)
    (primes : ∀ k M B : Nat, 0<M → ∃ d q : Nat, B<d ∧ (∃ t : Nat, d=2*t+1) ∧ d.Coprime M ∧
      P q ∧ q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1)
    (exclude : ∀ k d q, P q → q=2^(k+1)*d+1 → q%53=2 → 9∣q+1 →
      ∀ n, realizes n → valuation n % (2*(2^k*d)) ≠ 2^k*d)
    (k M B : Nat) (hM : 0<M) :
    ∃ d : Nat, B<d ∧ (∃ t : Nat, d=2*t+1) ∧ d.Coprime M ∧
      ∀ n, realizes n → ∀ u, (∃ t : Nat, u=2*t+1) → valuation n ≠ 2^k*d*u := by
  obtain ⟨d,q,db,odd,unit,qp,form,r53,nine⟩ := primes k M B hM
  refine ⟨d,db,odd,unit,?_⟩
  intro n hn u ou eqn
  obtain ⟨du,dform⟩ := odd
  obtain ⟨tu,tform⟩ := ou
  have mod2 : (d*u)%2=1 := by
    rw [Nat.mul_mod,show d%2=1 by omega,show u%2=1 by omega]
  apply exclude k d q qp form r53 nine n hn
  rw [eqn,Nat.mul_assoc]
  exact CofactorResidueLift.odd_multiple (Nat.two_pow_pos _) (by omega) mod2 (Nat.dvd_mul_right d u)

/-- Every arbitrarily late seed block is an excluded block as soon as the corresponding
canonical exponent residues are excluded. -/
theorem gaps {P : Nat → Prop} (realizes : Nat → Prop) (valuation : Nat → Nat)
    (blocks : ∀ k a s length B D : Nat, 0<s → ∃ j, B<j ∧ ∀ i : Nat, i<length →
      ∃ d q : Nat, D<d ∧ (∃ t : Nat, d=2*t+1) ∧ P q ∧ q=2^(k+1)*d+1 ∧ q%53=2 ∧
        9∣q+1 ∧ d∣a+s*(j+i))
    (exclude : ∀ k d q, P q → q=2^(k+1)*d+1 → q%53=2 → 9∣q+1 →
      ∀ n, realizes n → valuation n % (2*(2^k*d)) ≠ 2^k*d)
    (k a s length B : Nat) (hs : 0<s) (hs2 : 2∣s) (ha : a%2=1) :
    ∃ j, B<j ∧ ∀ i : Nat, i<length → ∀ n, realizes n →
      valuation n ≠ 2^k*(a+s*(j+i)) := by
  obtain ⟨j,jb,all⟩ := blocks k a s length B 0 hs
  refine ⟨j,jb,?_⟩
  intro i hi n hn same
  obtain ⟨d,q,hd,_,qp,form,r53,nine,div⟩ := all i hi
  apply exclude k d q qp form r53 nine n hn
  rw [same]
  exact CofactorResidueLift.odd_multiple (Nat.two_pow_pos _) hd (CofactorResidueLift.odd_affine ha hs2) div

end CofactorEndpointCore
