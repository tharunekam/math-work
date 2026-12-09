module
prelude
public import InfiniteCoprimeSelection
public import BoundedRepeatedPrime
public import CofactorReciprocity

@[expose] public section

namespace UniformBinary

/-- The prime 4d+1 certifies both shifted powers, and excludes every odd multiple
of d from the half binary valuation for each permitted repeated prime z≤Z. -/
structure ObstructionAt (Z d : Nat) : Prop where
  above : Z < d
  odd : ∃ t : Nat, d=2*t+1
  prime : Nat.Prime (4*d+1)
  residue : (4*d+1)%53=2
  successor : 9 ∣ (4*d+1)+1
  divides_two : (4*d+1) ∣ 2^(2*d)+1
  divides_fifty_three : (4*d+1) ∣ 53^(2*d)+1
  excludes : ∀ n z m : Nat, z≤Z → 3≠z → Erdos1052.IsUnitaryPerfect n →
    (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z) →
    m%2=1 → d∣m → padicValNat 2 n ≠ 2*m

/-- One strictly increasing sequence meets every individual cutoff and repeated-prime
bound. Its cofactors are pairwise coprime and coprime to the prescribed modulus. -/
theorem infinite_pairwise_obstructions (M : Nat) (hM : 0<M) (cut Z : Nat → Nat) :
    ∃ D : Nat → Nat,
      (∀ i, cut i<D i ∧ D i<D (i+1) ∧ (D i).Coprime M ∧ ObstructionAt (Z i) (D i)) ∧
      ∀ i j, i<j → (D i).Coprime (D j) := by
  refine InfiniteCoprimeSelection.select (fun i d => ObstructionAt (Z i) d) ?_ M hM cut
  intro i m b positive
  obtain ⟨d,q,large,odd,unit,prime,shape,r53,nine⟩ :=
    Uniform53.exists_seed_progression 1 m (max b (Z i)) positive
  have above : Z i<d := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) large
  have shape4 : q=4*d+1 := shape
  have binary := BinaryCofactor53.quadratic_character_binary_seed prime shape4 odd
  have fifty_three : q∣53^(2*d)+1 := Level18Uniform.reciprocity_seed (k:=1) prime shape r53
  refine ⟨d,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large,unit,
    ⟨above,odd,shape4 ▸ prime,shape4 ▸ r53,shape4 ▸ nine,
      shape4 ▸ binary,shape4 ▸ fifty_three,?_⟩⟩
  intro n z v small three hu unique oddv dvd
  exact fun eqn => Registered2657Binary.forbidden_from_binary_seed prime
    (CanonicalUniformArithmetic.q_two nine) (q_ne_of_large shape4 above small) three nine
    binary oddv hu unique eqn dvd

end UniformBinary
