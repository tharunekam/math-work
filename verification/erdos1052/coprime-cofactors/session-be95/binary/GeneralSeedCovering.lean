module
prelude
public import CofactorCovering


@[expose] public section

namespace CofactorCovering

/-- At every dyadic level, every natural arithmetic progression of positive step has
arbitrarily late blocks in which every term has a large odd seed divisor. Each
divisor d has a companion prime 2^(k+1)d+1 congruent to 2 modulo 53 and to 8 modulo 9. -/
theorem prime_seed_blocks {prime : Nat → Prop}
    (seeds : ∀ (k M D : Nat), 0<M → ∃ d q : Nat, D<d ∧ (∃ t : Nat, d=2*t+1) ∧ Nat.Coprime d M ∧ prime q ∧ q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1) (k a s length B D : Nat) (hs : 0<s) :
    ∃ j, B<j ∧ ∀ i : Nat, i<length → ∃ d q : Nat,
      D<d ∧ (∃ t : Nat, d=2*t+1) ∧ prime q ∧ q=2^(k+1)*d+1 ∧
      q%53=2 ∧ 9∣q+1 ∧ d∣a+s*(j+i) := by
  let P := fun d : Nat => D<d ∧ (∃ t : Nat, d=2*t+1) ∧ ∃ q : Nat,
    prime q ∧ q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1
  have fresh (C : Nat) (hC : 0<C) : ∃ d, 0<d ∧ Nat.Coprime d C ∧ P d := by
    obtain ⟨d,q,big,odd,cop,prime,shape,r53,r9⟩ := seeds k C D hC
    exact ⟨d,by omega,cop,big,odd,q,prime,shape,r53,r9⟩
  obtain ⟨j,hj,hblock⟩ := CofactorCovering.arbitrary_blocks P fresh a s length B hs
  refine ⟨j,hj,?_⟩
  intro i hi
  obtain ⟨d,⟨big,odd,q,prime,shape,r53,r9⟩,div⟩ := hblock i hi
  exact ⟨d,q,big,odd,prime,shape,r53,r9,div⟩
end CofactorCovering
