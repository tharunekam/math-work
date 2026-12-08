module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.ByCases
public import Init.Omega

public section

namespace E138Regularity.PhysicalProbeSampling

universe u

/-- For an injective partition with successive starting indices b*K,
every nonterminal cell has exactly K points, and the terminal cell has
fewer than 2*K. The index map itself can take values in any type. -/
theorem core_complete_partition_tail_lengths {X : Type u} {P K : Nat}
    (kp : 0<K) (x : Nat → X) (len : Fin (P/K) → Nat)
    (lower : ∀ b, K≤len b) (fits : ∀ b, b.val*K+len b≤P)
    (injective : ∀ z w : (b : Fin (P/K)) × Fin (len b),
      x (z.1.val*K+z.2.val)=x (w.1.val*K+w.2.val) → z=w) :
    ∀ b, (b.val+1<P/K → len b=K) ∧ len b<2*K := by
  intro b
  have ordinary (next : b.val+1<P/K) : len b=K := by
    let c : Fin (P/K) := ⟨b.val+1,next⟩
    have cp : 0<len c := Nat.lt_of_lt_of_le kp (lower c)
    have cap : len b≤K := by
      by_cases inRange : len b≤K
      · exact inRange
      · have long : K<len b := by omega
        let z : (i : Fin (P/K)) × Fin (len i) := ⟨b,⟨K,long⟩⟩
        let w : (i : Fin (P/K)) × Fin (len i) := ⟨c,⟨0,cp⟩⟩
        have eq : x (z.1.val*K+z.2.val)=x (w.1.val*K+w.2.val) := by
          change x (b.val*K+K)=x ((b.val+1)*K+0)
          rw [Nat.add_mul,Nat.one_mul,Nat.add_zero]
        have same : b=c := congrArg Sigma.fst (injective z w eq)
        have bad : b.val=b.val+1 := congrArg Fin.val same
        omega
    exact Nat.le_antisymm cap (lower b)
  refine ⟨ordinary,?_⟩
  by_cases next : b.val+1<P/K
  · rw [ordinary next]
    omega
  · have last : b.val+1=P/K := by have inside := b.isLt; omega
    have decomp : P=P%K+(P/K)*K := by simpa only [Nat.mul_comm K (P/K)] using (Nat.mod_add_div P K).symm
    rw [←last,Nat.add_mul,Nat.one_mul] at decomp
    have remain := Nat.mod_lt P kp
    have endBound := fits b
    omega

end E138Regularity.PhysicalProbeSampling
