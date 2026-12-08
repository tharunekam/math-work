prelude
import PrefixCollisionDeletion
import OrderedCoverage
import PairSumDefect
import CollisionOrientation

namespace DenseSidon.Sparse
open DenseSidon.Greedy

/-- Descending enumeration of the positive members up to the cutoff. -/
noncomputable def down (P : Nat → Prop) : Nat → List Nat
  | 0 => []
  | n+1 => @ite (List Nat) (P (n+1)) (Classical.propDecidable _) ((n+1)::down P n) (down P n)

theorem mem_down {P : Nat → Prop} {x n : Nat} : x∈down P n ↔ 0<x ∧ x≤n ∧ P x := by
  induction n with
  | zero => simp [down]; omega
  | succ n ih =>
    by_cases h : P (n+1)
    · rw [down,if_pos h,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨a,b,c⟩)
        · exact ⟨by omega,by omega,h⟩
        · exact ⟨a,by omega,c⟩
      · rintro ⟨a,b,c⟩
        by_cases he : x=n+1
        · exact Or.inl he
        · exact Or.inr ⟨a,by omega,c⟩
    · rw [down,if_neg h,ih]
      constructor
      · rintro ⟨a,b,c⟩; exact ⟨a,by omega,c⟩
      · rintro ⟨a,b,c⟩
        have ne : x≠n+1 := fun e => h (e ▸ c)
        exact ⟨a,by omega,c⟩

private theorem count_step (P : Nat → Prop) (n : Nat) :
    count P (n+1)=count P n + @ite Nat (P (n+1)) (Classical.propDecidable _) 1 0 := by
  unfold count points
  rw [List.range_succ (n:=n+1),List.filter_append,List.length_append]
  by_cases h : P (n+1) <;> simp [h]

/-- The number of distinct spoiled maxima is at most the number of redundant
unordered pair representations, on every prefix of the same input. -/
theorem lost_le_repeated_sums (P : Nat → Prop) (positive : ∀ t, P t → 0<t) (N : Nat) :
    count (discarded P) N ≤ repeats (pairSums (down P N)) := by
  induction N with
  | zero => simp [count,points,down,pairSums,repeats]
  | succ n ih =>
    rw [count_step,down]
    by_cases member : P (n+1)
    · rw [if_pos member,pairSums]
      by_cases bad : collisionMaximum P (n+1)
      · rw [if_pos (show discarded P (n+1) from ⟨member,bad⟩)]
        obtain ⟨y,u,v,hy,hu,hv,y_le,u_lt,v_lt,sum⟩ := old_representation bad
        have y_in : y∈(n+1)::down P n := by
          by_cases e : y=n+1
          · exact List.mem_cons.mpr (Or.inl e)
          · exact List.mem_cons.mpr (Or.inr (mem_down.mpr ⟨positive _ hy,by omega,hy⟩))
        have fresh : n+1+y∈((n+1)::down P n).map (fun b => n+1+b) := List.mem_map.mpr ⟨y,y_in,rfl⟩
        have old : n+1+y∈pairSums (down P n) := by
          rw [sum]
          exact sum_mem (mem_down.mpr ⟨positive _ hu,by omega,hu⟩) (mem_down.mpr ⟨positive _ hv,by omega,hv⟩)
        have := repeats_rises fresh old
        omega
      · have h : ¬discarded P (n+1) := fun b => bad b.2
        rw [if_neg h,Nat.add_zero]
        exact Nat.le_trans ih (repeats_mono _ _)
    · have h : ¬discarded P (n+1) := fun b => member b.1
      simpa only [if_neg h,if_neg member,Nat.add_zero] using ih

end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.last_copies_nodup
#print axioms DenseSidon.Sparse.representation_defect
#print axioms DenseSidon.Sparse.old_representation
#print axioms DenseSidon.Sparse.lost_le_repeated_sums
