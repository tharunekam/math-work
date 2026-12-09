module
prelude
public import InfiniteBinaryObstructions
public import BinaryHalfParity

@[expose] public section
namespace UniformBinary

/-- The two numbers attached to the same index are coprime as well. -/
theorem coprime_own_witness (d : Nat) : d.Coprime (4*d+1) :=
  (Nat.gcd_mul_right_add_right d 1 4).trans (Nat.gcd_one_right d)

/-- Under the valuation's canonical residue hypothesis, every multiplier H is allowed. -/
theorem ObstructionAt.excludes_all_multipliers {Z d : Nat} (seed : ObstructionAt Z d)
    {n z : Nat} (small : z≤Z) (three : 3≠z) (hu : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (four : padicValNat 2 n % 4=2) (H : Nat) :
    padicValNat 2 n ≠ 2*(H*d) :=
  fun eqn => seed.excludes n z (H*d) small three hu unique (odd_of_double four eqn)
    (Nat.dvd_mul_left d H) eqn

/-- The full products of each cofactor with its actual prime witness can be made
coprime in pairs and to the prescribed modulus. Thus different indices share no
prime factor even across a cofactor and another index's witness. -/
theorem infinite_disjoint_prime_obstructions (M : Nat) (hM : 0<M) (cut Z : Nat → Nat) :
    ∃ D : Nat → Nat,
      (∀ i, cut i<D i ∧ D i<D (i+1) ∧ (D i*(4*D i+1)).Coprime M ∧
        ObstructionAt (Z i) (D i)) ∧
      ∀ i j, i<j → (D i*(4*D i+1)).Coprime (D j*(4*D j+1)) := by
  let F (d : Nat) := d*(4*d+1)
  let P (i a : Nat) := ∃ d : Nat, F d=a ∧ cut i<d ∧ ObstructionAt (Z i) d
  have supply (i m b : Nat) (pos : 0<m) : ∃ a, b<a ∧ a.Coprime m ∧ P i a := by
    obtain ⟨E,all,_⟩ := infinite_pairwise_obstructions m pos
      (fun _ => max (max b m) (cut i)) (fun _ => Z i)
    obtain ⟨big,_,cop,seed⟩ := all 0
    let d := E 0
    have high : max b m < d := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) big
    have hb : b<d := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) high
    have hm : m<d := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) high
    have right : (4*d+1).Coprime m := seed.prime.coprime_iff_not_dvd.mpr
      (fun dvd => (Nat.not_le_of_lt (by omega : m<4*d+1)) (Nat.le_of_dvd pos dvd))
    exact ⟨F d,Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right d (by omega : 0<4*d+1)),
      Nat.Coprime.mul_left cop right,⟨d,rfl,Nat.lt_of_le_of_lt (Nat.le_max_right _ _) big,seed⟩⟩
  obtain ⟨A,all,pair⟩ := InfiniteCoprimeSelection.select P supply M hM cut
  let D (i : Nat) := Classical.choose (all i).2.2.2
  have data (i : Nat) : F (D i)=A i ∧ cut i<D i ∧ ObstructionAt (Z i) (D i) :=
    Classical.choose_spec (all i).2.2.2
  refine ⟨D,?_,?_⟩
  · intro i
    have asc : D i < D (i+1) := by
      apply Classical.byContradiction
      intro no
      have le := Nat.le_of_not_gt no
      have prod : F (D (i+1)) ≤ F (D i) := Nat.mul_le_mul le (by omega)
      rw [(data (i+1)).1,(data i).1] at prod
      exact Nat.not_le_of_lt (all i).2.1 prod
    have cop : (F (D i)).Coprime M := by rw [(data i).1]; exact (all i).2.2.1
    exact ⟨(data i).2.1,asc,cop,(data i).2.2⟩
  · intro i j lt
    change (F (D i)).Coprime (F (D j))
    rw [(data i).1,(data j).1]
    exact pair i j lt

end UniformBinary
